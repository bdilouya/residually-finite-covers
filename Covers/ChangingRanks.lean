module

public import Covers.Orders
public import Covers.Shears

@[expose] public section

section MAStep

/-! A triangular version of the test extension. Only the rank-compatible
ordered pairs need to have zero composite. Old and new projections may differ. -/
namespace Martin
open CountableCover Shears Filter
noncomputable section
open Classical
variable {G K : Type} [Group G] [Group K]

namespace Scheme
variable (a : Scheme G)
def S (n : ℕ) := (a.finite n).toFinset
def p (n : ℕ) := FreeGroup.lift (a.f n)
theorem p_of (n : ℕ) (x : G) : a.p n (FreeGroup.of x) = a.f n x := FreeGroup.lift_apply_of
theorem mem (n : ℕ) (x : G) : a.f n x ∈ a.S n :=
  (a.finite n).mem_toFinset.mpr ⟨x,rfl⟩
theorem base (n : ℕ) : 1 ∈ a.S n := (a.unit n) ▸ a.mem n 1
abbrev B (n : ℕ) := zone (a.S (n+1))

variable {a} {n : ℕ} {q : FreeGroup G →* K} (h : Chart (a.p n) q (a.S n))


def pair (e : h.Edge) (z : G) : V h.C (a.B n) :=
  if hz : z ∈ a.B n then
    if hy : z * a.f (n+1) e.val.2.1 ∈ a.B n then
      basis (h.src e) ⟨z,hz⟩ + basis (h.dst e) ⟨_,hy⟩
    else 0
  else 0

def bump (e : h.Edge) (c : h.C) (i : a.B n) : V h.C (a.B n) :=
  match a.J n e.val.2.1 (h.offset c (h.src e)) with
  | none => 0
  | some d => pair h e (i.val * d)

theorem reverse_offset (e : h.Edge) :
    h.offset (h.dst e) (h.src e) = (a.f n e.val.2.1)⁻¹ := by
  obtain ⟨_, ⟨k,x⟩, rfl⟩ := e
  have o : Inside (a.p n) (a.S n) 1 1 := .stay (by rw [map_one]; exact a.base n)
  have i : Inside (a.p n) (a.S n) 1 (FreeGroup.of x) := by
    simpa only [one_mul] using Inside.edge (p := a.p n) (A := a.S n) 1 x
      (by rw [map_one]; exact a.base n) (by rw [one_mul, p_of]; exact a.mem n x)
  change h.offset (h.col (k*q (FreeGroup.of x))) (h.col k) = (a.f n x)⁻¹
  simpa only [map_one, mul_one, p_of] using h.offset_link (h.link_walk k i o)

variable [Finite K]
local instance colF : Fintype h.C := Fintype.ofFinite _

def system : Data h.Edge h.C (a.B n) where
  src := h.src
  dst := h.dst
  valid e i j := i.val * a.f (n+1) e.val.2.1 = j.val
  close e f := e = f
  sigma := bump h
  refl _ := rfl
  symm _ _ := Eq.symm
  shape := by
    intro e c b
    unfold bump
    split
    · exact Or.inl rfl
    · unfold pair
      split
      · split
        · exact Or.inr ⟨_,_,rfl,rfl⟩
        · exact Or.inl rfl
      · exact Or.inl rfl
  atSrc := by
    intro e i j he
    simp only [bump, h.offset_self, a.start, mul_one]
    unfold pair
    rw [dite_eq_left i.property, dite_eq_left (show i.val * a.f (n+1) e.val.2.1 ∈ a.B n by
      rw [he]; exact j.property)]
    have hj : (⟨i.val * a.f (n+1) e.val.2.1, by rw [he]; exact j.property⟩ : a.B n) = j :=
      Subtype.ext he
    rw [hj]
  agree := by
    rintro e _ rfl i j hv
    simp only [bump, h.offset_self, a.start, mul_one, reverse_offset, a.back]
    rw [← hv, mul_inv_cancel_right]

def label (k : K) (x : G) := (system h).T (h.tag k x)

theorem track : Flat (a.p (n+1)) (a.B n) (transportKer q (label h)) := by
  refine track_flat q _ _ h.col _ ?_
  intro x i hx hy
  rw [map_mul q]
  have v : (system h).valid (h.tag (q x) i)
      ⟨a.p (n+1) x,hx⟩ ⟨a.p (n+1) (x*FreeGroup.of i),hy⟩ := by
    change a.p (n+1) x * a.f (n+1) i = a.p (n+1) (x * FreeGroup.of i)
    rw [map_mul, p_of]
  exact (system h).T_reverse v

theorem annihilate (e f : h.Edge)
    (hf : ∀ i j, (system h).valid f i j → bump h e (h.src f) i = bump h e (h.dst f) j)
    (v : V h.C (a.B n)) :
    (system h).inc e ((system h).inc f v) = 0 := by
  let D := system h
  have step (c : h.C) (b : a.B n) : D.inc e (D.sigma f c b) = 0 := by
    rcases D.shape f c b with he | ⟨i,j,hij,he⟩
    · rw [he, map_zero]
    · rw [he, map_add, D.inc_basis, D.inc_basis]
      change bump h e (h.src f) i + bump h e (h.dst f) j = 0
      rw [hf i j hij, twice]
  change D.inc e (∑ i : h.C × a.B n, v i • D.sigma f i.1 i.2) = 0
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, step, smul_zero]

end Scheme
end
end Martin

end MAStep

section MAPath

namespace Martin
open Filter CountableCover Shears
noncomputable section
open Classical
variable {G K : Type} [Group G] [Group K]

abbrev Wd (G : Type) := FreeGroup G
def realMap (G : Type) [Group G] : Wd G →* G := FreeGroup.lift id
theorem real_of (x : G) : realMap G (FreeGroup.of x) = x := FreeGroup.lift_apply_of

abbrev Mark (G : Type) := Wd G × G
def tip (e : Mark G) := e.1 * FreeGroup.of e.2
def Used (A : Finset (Wd G)) := {e : Mark G | e.1 ∈ A ∧ tip e ∈ A}

instance usedFinite (A : Finset (Wd G)) : Finite (Used A) := by
  let h : Used A → ↥A × ↥A := fun e => (⟨e.val.1,e.property.1⟩, ⟨tip e.val,e.property.2⟩)
  apply Finite.of_injective h
  rintro ⟨⟨x,i⟩,hx⟩ ⟨⟨y,j⟩,hy⟩ eq
  have e : (x, x * FreeGroup.of i) = (y, y * FreeGroup.of j) :=
    congrArg (fun p : ↥A × ↥A => (p.1.val,p.2.val)) eq
  obtain ⟨rfl,hij⟩ := Prod.mk.inj e
  have : i = j := FreeGroup.of_injective (mul_left_cancel hij)
  subst j
  rfl

namespace Scheme
variable (a : Scheme G)

theorem follows (w : Wd G) :
    ∀ᶠ n in atTop, a.p n w = a.f n (realMap G w) := by
  induction w using FreeGroup.induction_on with
  | one => exact Eventually.of_forall fun n => by rw [map_one,map_one,a.unit]
  | of x => exact Eventually.of_forall fun n => by rw [p_of,real_of]
  | inv_of x _ =>
    filter_upwards [a.mul x x⁻¹] with n hn
    rw [mul_inv_cancel, a.unit] at hn
    rw [map_inv, map_inv, p_of, real_of]
    exact inv_eq_of_mul_eq_one_right hn.symm
  | mul x y hx hy =>
    filter_upwards [hx,hy,a.mul (realMap G x) (realMap G y)] with n nx ny nm
    rw [map_mul,map_mul,nx,ny,nm]

theorem in_paths (w : Wd G) :
    ∀ᶠ n in atTop, Inside (a.p n) (a.S n) 1 w := by
  obtain ⟨A,hA⟩ := support_word (MonoidHom.id (Wd G)) w
  have paths {x y} (h : Inside (MonoidHom.id (Wd G)) A x y) :
      ∀ᶠ n in atTop, Inside (a.p n) (a.S n) x y := by
    induction h with
    | @stay x _ =>
      filter_upwards [a.follows x] with n hx
      exact .stay (by rw [hx]; exact a.mem _ _)
    | edge x i _ _ =>
      filter_upwards [a.follows x,a.follows (x*FreeGroup.of i)] with n hx hy
      exact .edge x i (by rw [hx]; exact a.mem _ _) (by rw [hy]; exact a.mem _ _)
    | rev _ ih => exact ih.mono fun _ h => h.rev
    | join _ _ h k => exact (h.and k).mono fun _ t => t.1.join t.2
  exact paths hA

def ok (n : ℕ) (r : G → ℕ) (e f : Mark G) : Prop :=
  r f.2 ≤ r e.2 →
    a.J n e.2 (a.p n (f.1⁻¹ * e.1)) =
    (a.J n e.2 (a.p n ((tip f)⁻¹ * e.1))).map (fun d => a.f (n+1) f.2 * d)

/-- Each finite list gives one finite set of constraints on transfers.
The ordering of this list may vary with the stage. -/
theorem eventually_ok (A : Finset (Wd G)) :
    ∀ᶠ n in atTop, ∃ r : G → ℕ, ∀ e f : Used A, a.ok n r e.val f.val := by
  let d (e f : Mark G) := realMap G ((tip f)⁻¹ * e.1)
  let offsets (e f : Mark G) : Finset G := {e.2, f.2, d e f, f.2 * d e f}
  let _ := Fintype.ofFinite (Used A)
  let S := (Finset.univ : Finset (Used A × Used A)).biUnion
    (fun p => offsets p.1.val p.2.val)
  have incl (e f : Used A) : offsets e.val f.val ⊆ S :=
    fun _ hx => Finset.mem_biUnion.mpr ⟨(e,f), Finset.mem_univ _, hx⟩
  have ev : ∀ᶠ n in atTop, ∀ e f : Used A,
      a.p n (f.val.1⁻¹ * e.val.1) = a.f n (f.val.2 * d e.val f.val) ∧
      a.p n ((tip f.val)⁻¹ * e.val.1) = a.f n (d e.val f.val) := by
    apply eventually_all.mpr
    intro e
    apply eventually_all.mpr
    intro f
    have eq : realMap G (f.val.1⁻¹ * e.val.1) = f.val.2 * d e.val f.val := by
      simp only [d,tip,map_mul,map_inv,real_of]
      group
    rw [← eq]
    exact (a.follows _).and (a.follows _)
  filter_upwards [a.good S, ev] with n good he
  obtain ⟨r, hr⟩ := good
  refine ⟨r, fun e f h => ?_⟩
  rw [(he e f).1, (he e f).2]
  exact hr e.val.2 (incl e f (by simp [offsets]))
    f.val.2 (incl e f (by simp [offsets]))
    (d e.val f.val) (incl e f (by simp [offsets])) (incl e f (by simp [offsets])) h

variable {a} {n : ℕ} {q : Wd G →* K} [Finite K]
  (h : Chart (a.p n) q (a.S n))

attribute [local instance] colF

def inc (k : K) (e : Mark G) : V h.C (a.B n) →+ V h.C (a.B n) :=
  ((system h).inc (h.tag (k*q e.1) e.2)).toAddMonoidHom

theorem triangular (k : K) (e f : Mark G)
    (he : Inside (a.p n) (a.S n) 1 e.1)
    (hf : Inside (a.p n) (a.S n) 1 f.1)
    (hg : Inside (a.p n) (a.S n) 1 (tip f))
    {r : G → ℕ} (okef : a.ok n r e f) (hr : r f.2 ≤ r e.2)
    (v : V h.C (a.B n)) : inc h k e (inc h k f v) = 0 := by
  refine annihilate h (h.tag (k*q e.1) e.2) (h.tag (k*q f.1) f.2) ?_ v
  intro i j hv
  change i.val * a.f (n+1) f.2 = j.val at hv
  let g := h.tag (k*q e.1) e.2
  let l := h.tag (k*q f.1) f.2
  have s : h.offset (h.src l) (h.src g) = a.p n (f.1⁻¹ * e.1) := by
    rw [map_mul,map_inv]
    exact h.offset_link (h.link_walk k hf he)
  have t : h.offset (h.dst l) (h.src g) = a.p n ((tip f)⁻¹ * e.1) := by
    change h.offset (h.col (k*q f.1*q (FreeGroup.of f.2))) (h.col (k*q e.1)) = _
    rw [mul_assoc, ← map_mul, map_mul (a.p n), map_inv]
    exact h.offset_link (h.link_walk k hg he)
  change bump h g (h.src l) i = bump h g (h.dst l) j
  unfold bump
  rw [s,t]
  have hx : g.val.2.1 = e.2 := rfl
  rw [hx, okef hr]
  cases a.J n e.2 (a.p n ((tip f)⁻¹ * e.1)) with
  | none => rfl
  | some d => simp only [Option.map_some, ← hv, mul_assoc]

end Scheme
end
end Martin

end MAPath

section MAProduct

/-! Coordinate ranks can differ. Only finitely many comparison tables occur,
so we can separate the product by tables and use one fixed order on each part. -/
namespace Martin

theorem finite_diagonal {E L : Type} [Finite E] {V : L → Type} [∀ i, AddCommGroup (V i)]
    (twice : ∀ i (v : V i), v + v = 0) (r : L → E → ℕ)
    (T : E → ∀ i, Equiv.Perm (V i)) (δ : E → ∀ i, V i →+ V i)
    (spec : ∀ e i v, T e i v = v + δ e i v)
    (zero : ∀ e f i, r i f ≤ r i e → ∀ v, δ e i (δ f i v) = 0) :
    (Subgroup.closure (Set.range T) : Set (∀ i, Equiv.Perm (V i))).Finite := by
  classical
  let table (i : L) : Set (E × E) := {p | r i p.1 ≤ r i p.2}
  let P := Set.range table
  let F (c : P) := {i : L // table i = c.val}
  let block (c : P) := ∀ i : F c, Equiv.Perm (V i.val)
  let proj (c : P) : (∀ i, Equiv.Perm (V i)) →* block c :=
    { toFun := fun g i => g i.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let B (c : P) := Subgroup.closure (Set.range (proj c ∘ T))
  have fin (c : P) : Finite (B c) := by
    obtain ⟨j, hj⟩ := c.property
    apply Set.finite_coe_iff.mpr
    apply Omega.finite_diagonal (V := fun i : F c => V i.val)
      (fun i => twice i.val) (fun e => (r j e : Ordinal.{0})) (proj c ∘ T)
      (fun e i => δ e i.val) (fun e i => spec e i.val)
    intro e f h i
    apply zero
    change (f,e) ∈ table i.val
    rw [i.property, ← hj]
    change r j f ≤ r j e
    exact_mod_cast h
  let A := Subgroup.closure (Set.range T)
  have mem (g : A) (c : P) : proj c g.val ∈ B c := by
    have le : A ≤ (B c).comap (proj c) := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨e, rfl⟩
      exact Subgroup.subset_closure ⟨e, rfl⟩
    exact le g.property
  let encode (g : A) (c : P) : B c := ⟨proj c g.val, mem g c⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective encode
  intro x y h
  apply Subtype.ext
  funext i
  let c : P := ⟨table i, i, rfl⟩
  exact congrArg (fun z : B c => z.val ⟨i, rfl⟩) (congrFun h c)

end Martin

end MAProduct

section MATower

namespace Martin
open CountableCover Shears Filter
noncomputable section
open Classical
variable {G : Type} [Group G]

structure Stage (a : Scheme G) (n : ℕ) where
  K : Type
  [grp : Group K]
  [fin : Finite K]
  q : Wd G →* K
  chart : Chart (a.p n) q (a.S n)

attribute [instance] Stage.grp Stage.fin
namespace Stage
variable {a : Scheme G} {n : ℕ} (t : Stage a n)
abbrev Space := V t.chart.C (a.B n)
abbrev E := Scheme.label t.chart

def advance : Stage a (n+1) where
  K := Transport t.K (Equiv.Perm t.Space)
  q := transportHom t.q t.E
  chart := ⟨a.base _, Scheme.track t.chart⟩

theorem init (a : Scheme G) : Nonempty (Stage a 0) := by
  obtain ⟨D,hD,fi,flat⟩ := initial_flat (a.p 0) (zone (a.S 0))
  have : Finite (Wd G ⧸ D) := Subgroup.finite_quotient_of_finiteIndex
  exact ⟨⟨Wd G ⧸ D, QuotientGroup.mk' D, a.base 0,
    by rw [QuotientGroup.ker_mk']; exact flat⟩⟩

def tower (a : Scheme G) : (n : ℕ) → Stage a n :=
  Nat.rec (init a).some (fun _ t => t.advance)

theorem successor (a : Scheme G) (m : ℕ) (w : Wd G) :
    w ∈ (tower a (m+1)).q.ker ↔
    w ∈ (tower a m).q.ker ∧ ∀ k, voltage (tower a m).q (tower a m).E k w = 1 :=
  mem_transportKer _ _ w

theorem shift (k : t.K) (z x : Wd G) (i : G)
    (hz : Inside (a.p n) (a.S n) 1 z) (hp : a.p n z = 1)
    (hx : Inside (a.p n) (a.S n) 1 x)
    (hy : Inside (a.p n) (a.S n) 1 (x*FreeGroup.of i)) :
    t.E (k*t.q z*t.q x) i = t.E (k*t.q x) i := by
  rw [mul_assoc, ← map_mul]
  unfold E Scheme.label
  congr 1
  apply t.chart.tag_eq k i _ _ hx hy
  · rw [map_mul,hp,one_mul]
  · exact hz.loop_left hp hx
  · rw [mul_assoc]; exact hz.loop_left hp hy

end Stage

namespace Scheme
open Stage
variable (a : Scheme G)
def Ready (s : Finset (Wd G)) (A : Finset (Wd G)) (n : ℕ) : Prop :=
  (∀ v ∈ A, Inside (a.p n) (a.S n) 1 v) ∧
  (∀ x ∈ wordSubgroup (realMap G) s, x ∈ loops (a.p n) (a.S n) (a.base n)) ∧
  (∃ r : G → ℕ, ∀ e f : Used A, a.ok n r e.val f.val)

theorem ready (s A : Finset (Wd G)) : ∀ᶠ n in atTop, a.Ready s A n := by
  have h1 : ∀ᶠ n in atTop, ∀ v ∈ A, Inside (a.p n) (a.S n) 1 v :=
    A.eventually_all.mpr fun v _ => a.in_paths v
  have h2 : ∀ᶠ n in atTop, ∀ x ∈ s,
      a.p n x = a.f n (realMap G x) ∧ Inside (a.p n) (a.S n) 1 x :=
    s.eventually_all.mpr fun x _ => (a.follows x).and (a.in_paths x)
  have h3 := a.eventually_ok A
  filter_upwards [h1,h2,h3] with n hn hm ho
  refine ⟨hn, ?_, ho⟩
  change wordSubgroup (realMap G) s ≤ _
  apply (Subgroup.closure_le _).mpr
  intro x hx
  obtain ⟨hp,hw⟩ := hm x hx.1
  exact ⟨hp.trans (by rw [MonoidHom.mem_ker.mp hx.2,a.unit]), hw⟩

abbrev Start (N : ℕ) := (n : {n : ℕ // N ≤ n}) × (tower a n.val).K
abbrev Vec {N : ℕ} (i : a.Start N) := (tower a i.1.val).Space
abbrev Tuple (N : ℕ) := ∀ i : a.Start N, Equiv.Perm (a.Vec i)

def action (N : ℕ) {A : Finset (Wd G)} (e : Used A) : a.Tuple N :=
  fun i => (tower a i.1.val).E (i.2 * (tower a i.1.val).q e.val.1) e.val.2

def pool (N : ℕ) (A : Finset (Wd G)) : Subgroup (a.Tuple N) :=
  Subgroup.closure (Set.range (a.action N (A := A)))

theorem pool_finite {N : ℕ} {s A : Finset (Wd G)} (hr : ∀ n ≥ N, a.Ready s A n) :
    (a.pool N A : Set (a.Tuple N)).Finite := by
  choose r hrank using fun i : a.Start N => (hr i.1.val i.1.property).2.2
  apply finite_diagonal (V := fun i : a.Start N => a.Vec i)
    (fun _ v => Shears.twice v) (fun i (e : Used A) => r i e.val.2)
    (a.action N) (fun e i => inc (tower a i.1.val).chart i.2 e.val)
  · exact fun _ _ _ => rfl
  intro e f i h v
  have hA := (hr i.1.val i.1.property).1
  exact triangular (tower a i.1.val).chart i.2 _ _
    (hA _ e.property.1) (hA _ f.property.1) (hA _ f.property.2) (hrank i e f) h v

end Scheme
end
end Martin

end MATower

section MAFinish

/-!
# From finite codes and finite tests to the cover

Each code value needs just one representative in the free group. The tests
detect every word with nontrivial true projection because, for that fixed
word, the projected path and endpoint are eventually correct.
-/

namespace Martin
open CountableCover OMA.S_mo_40991

/-- A finite coding that separates cosets gives a finite list of representatives. -/
theorem small_of_codes {F C : Type} [Group F] [Finite C] (R L : Subgroup F) (s : Finset F)
    (code : ↥(Subgroup.closure ((s : Set F) ∩ (R : Set F))) → C)
    (same : ∀ x y, code x = code y → x.val⁻¹ * y.val ∈ L) :
    SmallImage R L s := by
  classical
  let W := Subgroup.closure ((s : Set F) ∩ (R : Set F))
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice
    (fun c : Set.range code => show ∃ w : W, code w = c.val from c.property)
  have fin := Set.finite_range (fun c => (r c).val)
  refine ⟨fin.toFinset, fun x hx => ?_⟩
  let w : W := ⟨x, hx⟩
  let c : Set.range code := ⟨code w, w, rfl⟩
  exact ⟨(r c).val, fin.mem_toFinset.mpr ⟨c, rfl⟩, same w (r c) (hr c).symm⟩

/-- Quotient by the common kernel of the finite tests. -/
theorem finish {G : Type} [Group G] (a : Scheme G) (D : ℕ → Subgroup (Wd G))
    (hn : ∀ n, (D n).Normal) (hf : ∀ n, (D n).FiniteIndex)
    (flat : ∀ n, Flat (a.p n) (zone (a.S n)) (D n))
    (small : ∀ s, SmallImage (realMap G).ker (⨅ n, D n) s) :
    ∃ (H : Type) (_ : Group H) (N : Subgroup H) (_ : N.Normal),
      IsResiduallyFinite H ∧ LF N ∧ IsAmenable N ∧ Nonempty (H ⧸ N ≃* G) := by
  let L := ⨅ n, D n
  have normal : L.Normal :=
    ⟨fun x hx y => Subgroup.mem_iInf.mpr
      (fun n => (hn n).conj_mem x (Subgroup.mem_iInf.mp hx n) y)⟩
  have le : L ≤ (realMap G).ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    by_contra h
    obtain ⟨n, hw, he, hne⟩ := ((a.in_paths x).and ((a.follows x).and (a.ne _ h))).exists
    have incl := zone_large _ (a.base n)
    have eq := flat n 1 x (.stay (incl hw.ends.1)) (hw.mono incl)
      (by rw [inv_one, one_mul]; exact Subgroup.mem_iInf.mp hx n)
    exact hne (he.symm.trans (eq.symm.trans (map_one _)))
  have rf : IsResiduallyFinite (Wd G ⧸ L) := by
    apply rf_limit
    intro x hx
    obtain ⟨n, hx'⟩ := not_forall.mp (mt Subgroup.mem_iInf.mpr hx)
    exact ⟨D n, hn n, hf n, iInf_le D n, hx'⟩
  let q := QuotientGroup.lift L (realMap G) le
  have hs : Function.Surjective (realMap G) := fun x => ⟨FreeGroup.of x, real_of x⟩
  have onto : Function.Surjective q := QuotientGroup.lift_surjective_of_surjective _ _ hs _
  have lf : LF q.ker := lf_limit (realMap G) L le small
  exact ⟨Wd G ⧸ L, inferInstance, q.ker, inferInstance, rf, lf, amenable_of_lf lf,
    ⟨QuotientGroup.quotientKerEquivOfSurjective q onto⟩⟩

end Martin

end MAFinish

section MALimit

/-! Simultaneously control all late components of a fixed finite set of loops.
A single permutation tuple suffices over every translated starting state. -/
namespace Martin
open CountableCover OMA.S_mo_40991 Filter
noncomputable section
open Classical Stage
variable {G : Type} [Group G]
namespace Scheme
variable (a : Scheme G)

def row (N : ℕ) (z w : Wd G) : a.Tuple N :=
  fun i => voltage (tower a i.1.val).q (tower a i.1.val).E
    (i.2 * (tower a i.1.val).q z) w

theorem row_mul (N : ℕ) (z x y : Wd G) :
    a.row N z (x*y) = a.row N z x * a.row N (z*x) y := by
  funext i
  simp only [row, Pi.mul_apply, voltage_mul, map_mul, mul_assoc]

theorem row_inv (N : ℕ) (z x : Wd G) :
    a.row N z x⁻¹ = (a.row N (z*x⁻¹) x)⁻¹ := by
  funext i
  simp only [row, Pi.inv_apply, voltage_inv, map_mul, map_inv, mul_assoc]

variable {a} {s A : Finset (Wd G)} {N : ℕ}

theorem row_path (hr : ∀ n ≥ N, a.Ready s A n) {x y : Wd G}
    (hw : Inside (MonoidHom.id (Wd G)) A x y) :
    ∃ t ∈ a.pool N A, ∀ z ∈ wordSubgroup (realMap G) s,
      (a.row N z x)⁻¹ * a.row N z y = t := by
  induction hw with
  | stay _ => exact ⟨1, (a.pool N A).one_mem, fun _ _ => inv_mul_cancel _⟩
  | edge u i hu hv =>
    let e : Used A := ⟨(u,i),hu,hv⟩
    refine ⟨a.action N e, Subgroup.subset_closure ⟨e,rfl⟩, fun z hz => ?_⟩
    funext l
    let t := tower a l.1.val
    change walkDelta t.q t.E (l.2 * t.q z) u (u * FreeGroup.of i) = t.E (l.2 * t.q u) i
    rw [walkDelta_edge]
    have h := hr l.1.val l.1.property
    obtain ⟨hp,hw⟩ := h.2.1 z hz
    exact t.shift l.2 z u i hw hp (h.1 _ hu) (h.1 _ hv)
  | rev _ ih =>
    obtain ⟨t,ht,eq⟩ := ih
    refine ⟨t⁻¹,(a.pool N A).inv_mem ht,fun z hz => ?_⟩
    rw [← eq z hz,mul_inv_rev,inv_inv]
  | join _ _ h j =>
    obtain ⟨t,ht,eq⟩ := h
    obtain ⟨u,hu,eq'⟩ := j
    refine ⟨t*u,(a.pool N A).mul_mem ht hu,fun z hz => ?_⟩
    rw [← eq z hz, ← eq' z hz,mul_assoc, mul_inv_cancel_left]

theorem row_mem (hr : ∀ n ≥ N, a.Ready s A n)
    (ha : ∀ w ∈ s, Inside (MonoidHom.id (Wd G)) A 1 w)
    (x : Wd G) (hx : x ∈ wordSubgroup (realMap G) s) :
    ∃ t ∈ a.pool N A, ∀ z ∈ wordSubgroup (realMap G) s, a.row N z x = t := by
  induction hx using Subgroup.closure_induction with
  | mem x h =>
    obtain ⟨t,ht,eq⟩ := row_path hr (ha x h.1)
    refine ⟨t,ht,fun z hz => ?_⟩
    have one : a.row N z 1 = 1 := funext fun _ => voltage_one _ _ _
    simpa only [one,inv_one,one_mul] using eq z hz
  | one => exact ⟨1, (a.pool N A).one_mem, fun _ _ => funext fun _ => voltage_one _ _ _⟩
  | mul x y hx _ ih jh =>
    obtain ⟨t,ht,e⟩ := ih
    obtain ⟨u,hu,d⟩ := jh
    refine ⟨t*u,(a.pool N A).mul_mem ht hu, fun z hz => ?_⟩
    rw [row_mul,e z hz,d (z*x) (Subgroup.mul_mem _ hz hx)]
  | inv x hx ih =>
    obtain ⟨t,ht,e⟩ := ih
    refine ⟨t⁻¹,(a.pool N A).inv_mem ht, fun z hz => ?_⟩
    rw [row_inv,e (z*x⁻¹) (Subgroup.mul_mem _ hz (Subgroup.inv_mem _ hx))]

theorem recover (N : ℕ) (x y : Wd G)
    (h0 : (tower a N).q x = (tower a N).q y)
    (h : a.row N 1 x = a.row N 1 y) :
    x⁻¹*y ∈ ⨅ n, (tower a n).q.ker := by
  apply Subgroup.mem_iInf.mpr
  intro n
  have base : x⁻¹*y ∈ (tower a N).q.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,h0,inv_mul_cancel]
  have down : Antitone fun m => (tower a m).q.ker :=
    antitone_nat_of_succ_le fun m _ hm => ((successor a m _).mp hm).1
  rcases le_total n N with hn | hn
  · exact down hn base
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ m hm ih =>
    refine (successor a m _).mpr ⟨ih,fun k => ?_⟩
    let t := tower a m
    let l : a.Start N := ⟨⟨m,hm⟩, k * (t.q x)⁻¹⟩
    have eq : voltage t.q t.E (k*(t.q x)⁻¹*t.q 1) x =
        voltage t.q t.E (k*(t.q x)⁻¹*t.q 1) y := congrFun h l
    rw [map_one,mul_one] at eq
    change voltage t.q t.E k (x⁻¹ * y) = 1
    rw [voltage_mul,voltage_inv,map_inv,eq,inv_mul_cancel]

theorem small_image (a : Scheme G) (s : Finset (Wd G)) :
    SmallImage (realMap G).ker (⨅ n, (tower a n).q.ker) s := by
  obtain ⟨A,hA⟩ := support_list (MonoidHom.id (Wd G)) s
  obtain ⟨N,hN⟩ := eventually_atTop.mp (a.ready s A)
  have : Finite (a.pool N A) := Set.finite_coe_iff.mpr (a.pool_finite hN)
  let W := wordSubgroup (realMap G) s
  have h (x : W) : a.row N 1 x.val ∈ a.pool N A := by
    obtain ⟨t,ht,e⟩ := row_mem hN hA x.val x.property
    rw [e 1 W.one_mem]
    exact ht
  let code (x : W) : (tower a N).K × (a.pool N A) :=
    ((tower a N).q x.val, ⟨_,h x⟩)
  apply small_of_codes _ _ s code
  intro x y eq
  exact recover N x.val y.val (congrArg Prod.fst eq)
    (congrArg (fun z : (tower a N).K × (a.pool N A) => z.2.val) eq)

end Scheme

theorem cover (a : Scheme G) :
    ∃ (H : Type) (_ : Group H) (N : Subgroup H) (_ : N.Normal),
      IsResiduallyFinite H ∧ LF N ∧ IsAmenable N ∧ Nonempty (H ⧸ N ≃* G) := by
  exact finish a (fun n => (tower a n).q.ker) (fun n => inferInstance)
    (fun n => inferInstance) (fun n => (tower a n).chart.faithful) a.small_image

end
end Martin

end MALimit
