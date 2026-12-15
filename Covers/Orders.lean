module

public import Covers.FiniteTests

@[expose] public section

section MAScheme

namespace Martin
open Filter
variable {G : Type} [Group G]

def Ordered (S : Finset G) (f g : G → G) (J : G → G → Option G) : Prop :=
  ∃ r : G → ℕ, ∀ x ∈ S, ∀ y ∈ S, ∀ d ∈ S, y*d ∈ S → r y ≤ r x →
    J x (f (y*d)) = (J x (f d)).map (fun t => g y * t)

structure Scheme (G : Type) [Group G] where
  f : ℕ → G → G
  finite : ∀ n, (Set.range (f n)).Finite
  unit : ∀ n, f n 1 = 1
  ne : ∀ x, x ≠ 1 → ∀ᶠ n in atTop, f n x ≠ 1
  mul : ∀ x y, ∀ᶠ n in atTop, f n (x*y) = f n x * f n y
  J : ℕ → G → G → Option G
  start : ∀ n x, J n x 1 = some 1
  back : ∀ n x, J n x (f n x)⁻¹ = some (f (n+1) x)⁻¹
  good : ∀ S : Finset G, ∀ᶠ n in atTop, Ordered S (f n) (f (n+1)) (J n)

end Martin

end MAScheme

section MAFinite

namespace Martin
open Set

private abbrev Pattern (n : ℕ) :=
  (Fin n → Prop) × (Fin n → Fin n → Fin n → Fin n → Prop)

/-- Both parts of a pattern have only finitely many possibilities at fixed length. -/
private def pattern {G : Type} [Group G] {n : ℕ} (g : Fin n → G) : Pattern n :=
  (fun i => g i = 1, fun a b c d => (g a)⁻¹ * g b = (g c)⁻¹ * g d)

/-- A single countable subset realizes each finite diagram of equalities of
differences, and preserves the distinguished identity. -/
theorem palette (G : Type) [Group G] :
    ∃ A : Set G, A.Countable ∧ 1 ∈ A ∧ ∀ S : Finset G,
    ∃ f : G → G, f 1 = 1 ∧ (∀ x, f x ∈ A) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      (f a)⁻¹ * f b = (f c)⁻¹ * f d ↔ a⁻¹ * b = c⁻¹ * d) := by
  classical
  let T (n : ℕ) := Set.range (pattern (G := G) (n := n))
  have realizes (n : ℕ) (p : T n) : ∃ g : Fin n → G, pattern g = p.val := p.property
  choose g hg using realizes
  let B : Set G := ⋃ n, ⋃ p : T n, Set.range (g n p)
  have hB : B.Countable := Set.countable_iUnion fun n =>
    Set.countable_iUnion fun p => Set.countable_range (g n p)
  refine ⟨insert 1 B, hB.insert 1, Set.mem_insert _ _, ?_⟩
  intro S
  let e : S ≃ Fin S.card := S.equivFin
  let t (i : Fin S.card) := (e.symm i).val
  let p : T S.card := ⟨pattern t,t,rfl⟩
  let f (x : G) := if hx : x ∈ S then g S.card p (e ⟨x,hx⟩) else 1
  have he : pattern (g S.card p) = pattern t := hg _ _
  refine ⟨f, ?_, ?_, ?_⟩
  · by_cases hx : (1 : G) ∈ S
    · rw [show f 1 = _ from dite_eq_left hx]
      have h := congrFun (congrArg Prod.fst he) (e ⟨1,hx⟩)
      simpa [pattern,t] using h
    · exact dite_eq_right hx
  · intro x
    by_cases hx : x ∈ S
    · unfold f
      rw [dite_eq_left hx]
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion_of_mem S.card
        (Set.mem_iUnion_of_mem p (Set.mem_range_self _)))
    · exact (show f x = 1 from dite_eq_right hx) ▸ Set.mem_insert _ _
  · intro a ha b hb c hc d hd
    have h := congrFun (congrFun (congrFun (congrFun (congrArg Prod.snd he)
      (e ⟨a,ha⟩)) (e ⟨b,hb⟩)) (e ⟨c,hc⟩)) (e ⟨d,hd⟩)
    simpa only [f, dite_eq_left ha, dite_eq_left hb, dite_eq_left hc, dite_eq_left hd,
      pattern,t,Equiv.symm_apply_apply] using Iff.of_eq h

end Martin

end MAFinite

section MABase

namespace Martin
open Classical
noncomputable section
variable {G : Type} [Group G] {A : Set G}

structure Book (A : Set G) where
  count : A.Countable
  one : 1 ∈ A
  realize : ∀ S : Finset G, ∃ f : G → G, f 1 = 1 ∧ (∀ x, f x ∈ A) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      (f a)⁻¹ * f b = (f c)⁻¹ * f d ↔ a⁻¹ * b = c⁻¹ * d)

structure Exact (S : Finset G) (f : G → G) : Prop where
  unit : f 1 = 1
  inj : Set.InjOn f S
  mul : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S → f (x*y) = f x * f y

theorem Exact.restrict {S U : Finset G} {f : G → G} (h : Exact U f) (i : S ⊆ U) :
    Exact S f :=
  ⟨h.unit, h.inj.mono i, fun x hx y hy hxy => h.mul x (i hx) y (i hy) (i hxy)⟩

theorem Book.fresh (b : Book A) (S : Finset G) (u : 1 ∈ S) :
    ∃ f : G → A, Exact S (fun x => (f x).val) := by
  obtain ⟨g,hg,ha,he⟩ := b.realize S
  refine ⟨fun x => ⟨g x,ha x⟩, hg, ?_, ?_⟩
  · intro x hx y hy h
    simpa only [hg, inv_one, one_mul] using (he 1 u x hx 1 u y hy).mp
      (congrArg (fun t => (g 1)⁻¹ * t) h)
  · intro x hx y hy hxy
    have h := (he x hx (x*y) hxy 1 u y hy).mpr (by simp)
    rw [hg,inv_one,one_mul] at h
    exact (inv_mul_eq_iff_eq_mul.mp h)

abbrev Table (A : Set G) := Finset (A × A)

def read (t : Table A) (z : G) : Option G :=
  if h : ∃ w ∈ t, w.1.val = z then some h.choose.2.val else none

structure Condition (A : Set G) [Group G] where
  S : Finset G
  one : 1 ∈ S
  inv : ∀ x ∈ S, x⁻¹ ∈ S
  h : ℕ
  B : ℕ → Finset A
  f : ℕ → G → A
  T : ℕ → G → Table A
  bound : ∀ n ≤ h, ∀ x ∈ S, f n x ∈ B n
  last : Exact S (fun x => (f h x).val)

namespace Condition
variable (p q : Condition A)
def F (n : ℕ) (x : G) := (p.f n x).val
def J (n : ℕ) (x : G) := read (p.T n x)

def Step (S : Finset G) (n : ℕ) : Prop :=
  Ordered S (p.F n) (p.F (n+1)) (p.J n) ∧
  (∀ x ∈ S, p.J n x 1 = some 1) ∧
  (∀ x ∈ S, p.J n x (p.F n x)⁻¹ = some (p.F (n+1) x)⁻¹)

/-- The stronger condition is written first. -/
structure Extends (q p : Condition A) : Prop where
  sub : p.S ⊆ q.S
  height : p.h ≤ q.h
  widths : ∀ n ≤ p.h, q.B n = p.B n
  values : ∀ n ≤ p.h, ∀ x ∈ p.S, q.f n x = p.f n x
  tables : ∀ n < p.h, ∀ x ∈ p.S, q.T n x = p.T n x
  exactAt : ∀ n, p.h ≤ n → n ≤ q.h → Exact p.S (q.F n)
  steps : ∀ n, p.h ≤ n → n < q.h → q.Step p.S n

def Together (p q : Condition A) (R : Finset G) : Prop :=
  p.h = q.h ∧ (∀ n ≤ p.h, p.B n = q.B n) ∧
  (∀ n ≤ p.h, ∀ x ∈ R, p.f n x = q.f n x) ∧
  (∀ n < p.h, ∀ x ∈ R, p.T n x = q.T n x) ∧
  (∀ z ∈ Subgroup.closure (R : Set G), (z ∈ p.S ↔ z ∈ q.S) ∧
    (z ∈ p.S → p.f p.h z = q.f q.h z))

end Condition
end
end Martin

end MABase

section MAOrder

namespace Martin
open Classical
noncomputable section
variable {G : Type} [Group G] {A : Set G}

theorem Exact.congr {S : Finset G} {f g : G → G} (h : Exact S f) (hu : 1 ∈ S)
    (eq : ∀ x ∈ S, g x = f x) : Exact S g := by
  refine ⟨(eq 1 hu).trans h.unit, ?_, ?_⟩
  · intro x hx y hy he
    exact h.inj hx hy ((eq x hx).symm.trans (he.trans (eq y hy)))
  · intro x hx y hy hxy
    rw [eq _ hxy, eq _ hx, eq _ hy, h.mul x hx y hy hxy]

def Moves (S : Finset G) (f g : G → G) (J : G → G → Option G) : Prop :=
  Ordered S f g J ∧ (∀ x ∈ S, J x 1 = some 1) ∧
    (∀ x ∈ S, J x (f x)⁻¹ = some (g x)⁻¹)

namespace Condition

theorem copyStep {S : Finset G} {n : ℕ} {p : Condition A}
    {f g : G → G} {J : G → G → Option G} (h : Moves S f g J)
    (a : ∀ x ∈ S, p.F n x = f x) (b : ∀ x ∈ S, p.F (n+1) x = g x)
    (c : ∀ x ∈ S, p.J n x = J x) : p.Step S n := by
  obtain ⟨⟨r,hr⟩,start,back⟩ := h
  refine ⟨⟨r,?_⟩,fun x hx => by rw [c x hx,start x hx],fun x hx => ?_⟩
  · intro x hx y hy d hd hyd le
    rw [c x hx, a _ hyd, a _ hd, b _ hy, hr x hx y hy d hd hyd le]
  · rw [c _ hx, a _ hx, b _ hx, back x hx]

theorem Step.restrict {S U : Finset G} {p : Condition A} {n : ℕ}
    (h : p.Step U n) (i : S ⊆ U) : p.Step S n := by
  obtain ⟨⟨r,hr⟩,start,back⟩ := h
  exact ⟨⟨r,fun x hx y hy d hd hyd => hr x (i hx) y (i hy) d (i hd) (i hyd)⟩,
    fun x hx => start x (i hx),fun x hx => back x (i hx)⟩

theorem refl (p : Condition A) : p.Extends p := by
  refine ⟨Finset.Subset.refl _,le_rfl,fun _ _ => rfl,fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl,?_,fun _ h k => (k.not_ge h).elim⟩
  intro n hn hm
  rw [le_antisymm hm hn]
  exact p.last

theorem trans {r q p : Condition A} (a : r.Extends q) (b : q.Extends p) : r.Extends p := by
  refine ⟨b.sub.trans a.sub, b.height.trans a.height,
    fun n hn => (a.widths n (hn.trans b.height)).trans (b.widths n hn),
    fun n hn x hx => (a.values n (hn.trans b.height) x (b.sub hx)).trans (b.values n hn x hx),
    fun n hn x hx => (a.tables n (hn.trans_le b.height) x (b.sub hx)).trans (b.tables n hn x hx),
    ?_,?_⟩
  · intro n hn hm
    rcases le_total q.h n with e | e
    · exact (a.exactAt n e hm).restrict b.sub
    · exact (b.exactAt n hn e).congr p.one
        (fun x hx => congrArg Subtype.val (a.values n e x (b.sub hx)))
  · intro n hn hm
    rcases le_or_gt q.h n with e | e
    · exact (a.steps n e hm).restrict b.sub
    · exact copyStep (p := r) (n := n) (f := q.F n) (g := q.F (n+1)) (J := q.J n)
        (b.steps n hn e)
        (fun x hx => congrArg Subtype.val (a.values n e.le x (b.sub hx)))
        (fun x hx => congrArg Subtype.val (a.values (n+1) e x (b.sub hx)))
        (fun x hx => congrArg read (a.tables n e x (b.sub hx)))

instance : Preorder (Condition A) where
  le := Extends
  le_refl := refl
  le_trans := fun _ _ _ => trans

end Condition
end
end Martin

end MAOrder

section MAChain

/-!
# Selecting compatible conditions by thinning an uncountable family

Choose a maximal finite root carried by uncountably many conditions of the
same support size. Outside the root each element belongs to only countably
many of those supports. One more thinning by a root-dependent natural number
then suffices to choose two supports meeting exactly in the root.
-/

namespace Martin

open scoped Classical

theorem small_closure {G : Type} [Group G] (R : Finset G) :
    (Subgroup.closure (R : Set G) : Set G).Countable := by
  let p : FreeGroup R →* G := FreeGroup.lift (fun x : R => x.val)
  have sub : Subgroup.closure (R : Set G) ≤ p.range := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    exact ⟨FreeGroup.of (⟨x,hx⟩ : R), FreeGroup.lift_apply_of⟩
  exact (Set.countable_range p).mono sub

private theorem thin {P : Type} {t : Set P} (ht : ¬ t.Countable) (f : P → ℕ) :
    ∃ n, ¬ {p ∈ t | f p = n}.Countable := by
  by_contra! h
  apply ht
  apply (Set.countable_iUnion h).mono
  intro p hp
  exact Set.mem_iUnion.mpr ⟨f p,hp,rfl⟩

private theorem hit {P : Type} {u v : Set P} (hu : ¬ u.Countable) (hv : v.Countable) :
    ∃ p ∈ u, p ∉ v := by
  apply Set.not_subset.mp
  exact fun h => hu (hv.mono h)

/-- If matching a natural number determined by the overlap guarantees
compatibility, every uncountable set contains two compatible conditions. -/
theorem delta_pair {P G : Type} (S : P → Finset G) (Good : P → P → Prop)
    (code : ∀ R : Finset G, ∃ f : P → ℕ, ∀ p q, S p ∩ S q = R → f p = f q → Good p q)
    (t : Set P) (ht : ¬ t.Countable) :
    ∃ p ∈ t, ∃ q ∈ t, p ≠ q ∧ Good p q := by
  obtain ⟨m,hm⟩ := thin ht (fun p => (S p).card)
  let U (R : Finset G) := {p ∈ t | (S p).card = m ∧ R ⊆ S p}
  let B (j : ℕ) := ∃ R : Finset G, R.card = j ∧ ¬ (U R).Countable
  have hb : B 0 := by
    refine ⟨∅,rfl,?_⟩
    intro hc
    apply hm
    apply hc.mono
    intro p hp
    exact ⟨hp.1,hp.2,Finset.empty_subset _⟩
  obtain ⟨R,hR,large⟩ := Nat.findGreatest_spec (P := B) (Nat.zero_le m) hb
  have few (z : G) (hz : z ∉ R) : {p ∈ U R | z ∈ S p}.Countable := by
    by_contra many
    obtain ⟨p,hp,-⟩ := hit many Set.countable_empty
    have bnd : (insert z R).card ≤ m :=
      (Finset.card_le_card (Finset.insert_subset hp.2 hp.1.2.2)).trans_eq hp.1.2.1
    have bigger : Nat.findGreatest B m < (insert z R).card := by
      rw [Finset.card_insert_of_notMem hz,hR]
      exact Nat.lt_succ_self _
    apply Nat.findGreatest_is_greatest bigger bnd
    refine ⟨insert z R,rfl,?_⟩
    intro h
    apply many
    apply h.mono
    intro q hq
    exact ⟨hq.1.1,hq.1.2.1,Finset.insert_subset hq.2 hq.1.2.2⟩
  obtain ⟨f,hf⟩ := code R
  obtain ⟨n,hn⟩ := thin large f
  obtain ⟨p,hp,-⟩ := hit hn Set.countable_empty
  let bad := ⋃ z ∈ ((S p \ R : Finset G) : Set G), {q ∈ U R | z ∈ S q}
  have count : bad.Countable :=
    (S p \ R).finite_toSet.countable.biUnion (fun z hz => few z (Finset.mem_sdiff.mp hz).2)
  obtain ⟨q,hq,havoid⟩ := hit hn (count.insert p)
  refine ⟨p,hp.1.1,q,hq.1.1,?_,hf p q ?_ (hp.2.trans hq.2.symm)⟩
  · exact fun he => havoid (Or.inl he.symm)
  · apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨hzp,hzq⟩ := Finset.mem_inter.mp hz
      by_contra hnr
      have hs : z ∈ ((S p \ R : Finset G) : Set G) := Finset.mem_sdiff.mpr ⟨hzp,hnr⟩
      exact havoid (Or.inr (Set.mem_biUnion hs ⟨hq.1,hzq⟩))
    · exact fun z hz => Finset.mem_inter.mpr ⟨hp.1.2.2 hz,hq.1.2.2 hz⟩

end Martin

end MAChain

section MACode

/-!
# Matching the shared histories

For each candidate intersection record all old data there. Also record
the last-stage labels of all support points belonging to the subgroup
generated by the intersection. That subgroup is countable, so the two
finite graphs can be encoded by a natural number.
-/

namespace Martin
open scoped Classical
noncomputable section
variable {G : Type} [Group G] {A : Set G}

private abbrev GroupOf (R : Finset G) := ↥(Subgroup.closure (R : Set G))
private abbrev Entry (R : Finset G) (A : Set G) :=
  Finset A × (R → A × Table A)

private def entry (R : Finset G) (p : Condition A) (n : ℕ) : Entry R A :=
  (p.B n,fun x => (p.f n x, p.T n x))

private def history (R : Finset G) (p : Condition A) : Finset (ℕ × Entry R A) :=
  (Finset.range (p.h+1)).image (fun n => (n,entry R p n))

private theorem mem_history (R : Finset G) (p : Condition A) (n : ℕ) (a : Entry R A) :
    (n,a) ∈ history R p ↔ n ≤ p.h ∧ entry R p n = a := by
  simp [history]

private theorem root_finite (R : Finset G) (p : Condition A) :
    {z : GroupOf R | z.val ∈ p.S}.Finite :=
  p.S.finite_toSet.preimage Subtype.val_injective.injOn

private def rootGraph (R : Finset G) (p : Condition A) : Finset (GroupOf R × A) :=
  (root_finite R p).toFinset.image fun z => (z,p.f p.h z.val)

private theorem mem_rootGraph (R : Finset G) (p : Condition A) (z : GroupOf R) (a : A) :
    (z,a) ∈ rootGraph R p ↔ z.val ∈ p.S ∧ p.f p.h z.val = a := by
  simp [rootGraph]

private theorem pair_code (b : Book A) (R : Finset G) :
    ∃ c : Condition A → ℕ, ∀ p q, c p = c q → p.Together q R := by
  let : Countable A := b.count.to_subtype
  let : Countable (GroupOf R) := (small_closure R).to_subtype
  let C := ℕ × Finset (ℕ × Entry R A) × Finset (GroupOf R × A)
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat C
  refine ⟨fun p => f (p.h,history R p,rootGraph R p),?_⟩
  intro p q h
  obtain ⟨hheight,hrest⟩ := Prod.mk.inj (hf h)
  obtain ⟨hh,hg⟩ := Prod.mk.inj hrest
  have old (n : ℕ) (hn : n ≤ p.h) : entry R p n = entry R q n := by
    have hm := (mem_history R p n _).mpr ⟨hn,rfl⟩
    rw [hh] at hm
    exact ((mem_history R q n _).mp hm).2.symm
  refine ⟨hheight,fun n hn => congrArg Prod.fst (old n hn),?_,?_,?_⟩
  · intro n hn x hx
    exact congrArg Prod.fst (congrFun (congrArg Prod.snd (old n hn)) ⟨x,hx⟩)
  · intro n hn x hx
    exact congrArg Prod.snd (congrFun (congrArg Prod.snd (old n hn.le)) ⟨x,hx⟩)
  · intro z hz
    let y : GroupOf R := ⟨z,hz⟩
    have forward (h : z ∈ p.S) : z ∈ q.S ∧ p.f p.h z = q.f q.h z := by
      have hm := (mem_rootGraph R p y _).mpr ⟨h,rfl⟩
      rw [hg] at hm
      obtain ⟨hz',he⟩ := (mem_rootGraph R q y _).mp hm
      exact ⟨hz',he.symm⟩
    refine ⟨⟨fun h => (forward h).1,?_⟩,fun h => (forward h).2⟩
    intro h
    have hm := (mem_rootGraph R q y _).mpr ⟨h,rfl⟩
    rw [← hg] at hm
    exact ((mem_rootGraph R p y _).mp hm).1

theorem matching (b : Book A) (t : Set (Condition A)) (ht : ¬ t.Countable) :
    ∃ p ∈ t, ∃ q ∈ t, p ≠ q ∧ p.Together q (p.S ∩ q.S) := by
  apply delta_pair Condition.S (fun p q => p.Together q (p.S ∩ q.S)) _ t ht
  intro R
  obtain ⟨f,hf⟩ := pair_code b R
  refine ⟨f,fun p q he h => ?_⟩
  rw [he]
  exact hf p q h

end
end Martin

end MACode

section MABridge

/-! Use two ranks on each side of a merge. A shared letter only transfers
the common part. A private letter transfers its full old support. -/
namespace Martin.Condition
open Classical
noncomputable section
variable {G : Type} [Group G] {A : Set G}

def region (p : Condition A) (R : Finset G) (x : G) :=
  if x ∈ R then R else p.S

def bridge (p : Condition A) (R : Finset G) (g : G → A) (x : G) : Table A :=
  (p.region R x).image (fun d => (p.f p.h d,g d))

variable {p q : Condition A} {R : Finset G} {g : G → A}

theorem lookup (i : R ⊆ p.S) (x d : G) (hd : d ∈ p.S) :
    read (p.bridge R g x) (p.F p.h d) =
      if d ∈ p.region R x then some (g d).val else none := by
  have sub : p.region R x ⊆ p.S := by unfold region; split <;> first | assumption | exact Finset.Subset.refl _
  have eq (w : A × A) (hw : w ∈ p.bridge R g x) (e : w.1.val = p.F p.h d) :
      d ∈ p.region R x ∧ w.2.val = (g d).val := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    have h : z = d := p.last.inj (sub hz) hd e
    subst z
    exact ⟨hz,rfl⟩
  unfold read
  split
  · rename_i h
    have hw := eq h.choose h.choose_spec.1 h.choose_spec.2
    rw [ite_eq_left hw.1, hw.2]
  · rename_i h
    rw [ite_eq_right]
    exact fun hm => h ⟨(p.f p.h d,g d),Finset.mem_image.mpr ⟨d,hm,rfl⟩,rfl⟩

theorem agree (h : p.Together q R) (x : G) (hx : x ∈ R) (g : G → A) :
    p.bridge R g x = q.bridge R g x := by
  simp only [bridge,region,ite_eq_left hx]
  apply Finset.image_congr
  intro d hd
  dsimp only
  rw [h.1, h.2.2.1 q.h h.1.ge d hd]

def ClosedRoot (p : Condition A) (R : Finset G) : Prop :=
  R ⊆ p.S ∧ ∀ d ∈ p.S, d ∈ Subgroup.closure (R : Set G) → d ∈ R

theorem roots (h : p.Together q (p.S ∩ q.S)) :
    p.ClosedRoot (p.S ∩ q.S) ∧ q.ClosedRoot (p.S ∩ q.S) := by
  refine ⟨⟨Finset.inter_subset_left, ?_⟩, ⟨Finset.inter_subset_right, ?_⟩⟩
  · intro d hd he
    exact Finset.mem_inter.mpr ⟨hd,(h.2.2.2.2 d he).1.mp hd⟩
  · intro d hd he
    exact Finset.mem_inter.mpr ⟨(h.2.2.2.2 d he).1.mpr hd,hd⟩

theorem move (root : p.ClosedRoot R) (new : Exact p.S (fun x => (g x).val)) :
    Moves p.S (p.F p.h) (fun x => (g x).val) (fun x => read (p.bridge R g x)) := by
  let H := Subgroup.closure (R : Set G)
  let r (x : G) : ℕ := if x ∈ R then 0 else 1
  have mem (x : G) (hx : x ∈ p.S) : x ∈ R ↔ x ∈ H :=
    ⟨fun h => Subgroup.subset_closure h, root.2 x hx⟩
  have unit : p.F p.h 1 = 1 := p.last.unit
  refine ⟨⟨r,?_⟩,?_,?_⟩
  · intro x _ y hy d hd hyd le
    have sync : y*d ∈ p.region R x ↔ d ∈ p.region R x := by
      unfold region
      split
      · rename_i hx
        have hr : y ∈ R := by
          by_contra hn
          simp [r,hx,hn] at le
        rw [mem _ hyd, mem _ hd]
        exact H.mul_mem_cancel_left ((mem _ hy).mp hr)
      · exact iff_of_true hyd hd
    dsimp only
    rw [lookup root.1 x _ hyd, lookup root.1 x _ hd]
    simp only [sync]
    split
    · exact congrArg some (new.mul y hy d hd hyd)
    · rfl
  · intro x _
    have own : 1 ∈ p.region R x := by
      unfold region
      split
      · exact (mem _ p.one).mpr H.one_mem
      · exact p.one
    have a := lookup (g := g) root.1 x 1 p.one
    rw [unit,ite_eq_left own] at a
    exact a.trans (congrArg some new.unit)
  · intro x hx
    have hi := p.inv x hx
    have own : x⁻¹ ∈ p.region R x := by
      unfold region
      split
      · rename_i hr
        exact (mem _ hi).mpr (H.inv_mem ((mem _ hx).mp hr))
      · exact hi
    have inv {f : G → G} (ok : Exact p.S f) : f x⁻¹ = (f x)⁻¹ := by
      have hh := ok.mul x hx _ hi (by rw [mul_inv_cancel]; exact p.one)
      rw [mul_inv_cancel, ok.unit] at hh
      exact (inv_eq_of_mul_eq_one_right hh.symm).symm
    have a := lookup (g := g) root.1 x _ hi
    rw [inv (f := p.F p.h) p.last,ite_eq_left own] at a
    exact a.trans (congrArg some (inv new))

end
end Martin.Condition

end MABridge

section MAJoin

namespace Martin.Condition
open Classical
noncomputable section
variable {G : Type} [Group G] {A : Set G}

private theorem next_ext {p r : Condition A} {g : G → A} {R : Finset G}
    (root : p.ClosedRoot R) (i : p.S ⊆ r.S) (h : r.h = p.h+1)
    (width : ∀ n ≤ p.h, r.B n = p.B n)
    (val : ∀ n ≤ p.h, ∀ x ∈ p.S, r.f n x = p.f n x)
    (tab : ∀ n < p.h, ∀ x ∈ p.S, r.T n x = p.T n x)
    (last : r.f r.h = g) (edge : ∀ x ∈ p.S, r.T p.h x = p.bridge R g x) :
    r.Extends p := by
  have eq : ∀ x ∈ p.S, r.F p.h x = p.F p.h x :=
    fun x hx => congrArg Subtype.val (val p.h le_rfl x hx)
  have fresh : Exact p.S (fun x => (g x).val) := by
    rw [← last]
    exact r.last.restrict i
  refine ⟨i,by omega,width,val,tab,?_,?_⟩
  · intro n hn hm
    rcases show n = p.h ∨ n = r.h by omega with e | e
    · rw [e]
      exact Exact.congr p.last p.one eq
    · rw [e]
      exact r.last.restrict i
  · intro n hn hm
    rw [show n = p.h by omega]
    apply copyStep (move root fresh) eq
    · intro x _
      rw [← h,F,last]
    · exact fun x hx => congrArg read (edge x hx)

/-- Amalgamate at one fresh level. The finite target U can also contain
new letters, whose past labels carry no commitments. -/
theorem join (b : Book A) (p q : Condition A) (h : p.Together q (p.S ∩ q.S))
    (U : Finset G) (ip : p.S ⊆ U) (iq : q.S ⊆ U) (iv : ∀ x ∈ U, x⁻¹ ∈ U) :
    ∃ r : Condition A, r ≤ p ∧ r ≤ q ∧ U = r.S ∧ r.h = p.h+1 := by
  let R := p.S ∩ q.S
  have u := ip p.one
  obtain ⟨g,hg⟩ := b.fresh U u
  let old (n : ℕ) (x : G) := if x ∈ p.S then p.f n x else
    if x ∈ q.S then q.f n x else p.f n 1
  let tr (n : ℕ) (x : G) := if x ∈ p.S then p.T n x else q.T n x
  let line (x : G) := if x ∈ p.S then p.bridge R g x else q.bridge R g x
  let r : Condition A :=
    { S := U
      one := u
      inv := iv
      h := p.h+1
      B := fun n => if n ≤ p.h then p.B n else U.image g
      f := fun n => if n ≤ p.h then old n else g
      T := fun n => if n < p.h then tr n else line
      bound := by
        intro n _ x hx
        by_cases hn : n ≤ p.h
        · rw [ite_eq_left hn, ite_eq_left hn]
          unfold old
          split
          · exact p.bound _ hn _ (by assumption)
          · split
            · rw [h.2.1 _ hn]
              exact q.bound _ (hn.trans_eq h.1) _ (by assumption)
            · exact p.bound _ hn _ p.one
        · rw [ite_eq_right hn, ite_eq_right hn]
          exact Finset.mem_image_of_mem _ hx
      last := by simpa only [Nat.not_succ_le_self, ite_false] using hg }
  have last : r.f r.h = g := ite_eq_right (Nat.not_succ_le_self _)
  obtain ⟨rp,rq⟩ := roots h
  refine ⟨r,?_,?_,rfl,rfl⟩
  · refine next_ext rp ip rfl (fun n hn => ite_eq_left hn) ?_ ?_ last ?_
    · intro n hn x hx
      change (if n ≤ p.h then old n else g) x = _
      rw [ite_eq_left hn]
      exact ite_eq_left hx
    · intro n hn x hx
      change (if n < p.h then tr n else line) x = _
      rw [ite_eq_left hn]
      exact ite_eq_left hx
    · intro x hx
      change (if p.h < p.h then tr p.h else line) x = _
      rw [ite_eq_right (lt_irrefl _)]
      exact ite_eq_left hx
  · refine next_ext rq iq (congrArg Nat.succ h.1) ?_ ?_ ?_ last ?_
    · intro n hn
      have le := hn.trans_eq h.1.symm
      exact (ite_eq_left le).trans (h.2.1 _ le)
    · intro n hn x hx
      have le := hn.trans_eq h.1.symm
      change (if n ≤ p.h then old n else g) x = _
      rw [ite_eq_left le]
      unfold old
      split
      · exact h.2.2.1 _ le _ (Finset.mem_inter.mpr ⟨by assumption,hx⟩)
      · rfl
    · intro n hn x hx
      have lt := hn.trans_eq h.1.symm
      change (if n < p.h then tr n else line) x = _
      rw [ite_eq_left lt]
      unfold tr
      split
      · exact h.2.2.2.1 _ lt _ (Finset.mem_inter.mpr ⟨by assumption,hx⟩)
      · rfl
    · intro x hx
      change (if q.h < p.h then tr q.h else line) x = _
      rw [ite_eq_right h.1.le.not_gt]
      unfold line
      split
      · exact agree h x (Finset.mem_inter.mpr ⟨by assumption,hx⟩) _
      · rfl

theorem ccc (b : Book A) (t : Set (Condition A)) (ht : ¬ t.Countable) :
    ∃ p ∈ t, ∃ q ∈ t, p ≠ q ∧ ∃ r, r ≤ p ∧ r ≤ q := by
  obtain ⟨p,hp,q,hq,ne,h⟩ := matching b t ht
  have iv : ∀ x ∈ p.S ∪ q.S, x⁻¹ ∈ p.S ∪ q.S := by
    intro x hx
    exact Finset.mem_union.mpr ((Finset.mem_union.mp hx).imp (p.inv x) (q.inv x))
  obtain ⟨r,rp,rq,_⟩ := join b p q h _ Finset.subset_union_left Finset.subset_union_right iv
  exact ⟨p,hp,q,hq,ne,r,rp,rq⟩

end
end Martin.Condition

end MAJoin

section MANormal

namespace Martin
open Filter

/-- Repair exceptional values at each letter while keeping every prescribed
finite collection of eventual conditions. -/
theorem normalize {G : Type} [Group G] (f : ℕ → G → G) (J : ℕ → G → G → Option G)
    (fin : ∀ n, (Set.range (f n)).Finite)
    (unit : ∀ᶠ n in atTop, f n 1 = 1)
    (ne : ∀ x, x ≠ 1 → ∀ᶠ n in atTop, f n x ≠ 1)
    (mul : ∀ x y, ∀ᶠ n in atTop, f n (x*y) = f n x * f n y)
    (start : ∀ x, ∀ᶠ n in atTop, J n x 1 = some 1)
    (back : ∀ x, ∀ᶠ n in atTop, J n x (f n x)⁻¹ = some (f (n+1) x)⁻¹)
    (good : ∀ S : Finset G, ∀ᶠ n in atTop, Ordered S (f n) (f (n+1)) (J n)) :
    Nonempty (Scheme G) := by
  classical
  have pivot : ∃ z : G, ∀ x : G, x ≠ 1 → z ≠ 1 := by
    by_cases he : ∃ z : G, z ≠ 1
    · obtain ⟨z,hz⟩ := he
      exact ⟨z,fun _ _ => hz⟩
    · exact ⟨1,fun x hx => (he ⟨x,hx⟩).elim⟩
  obtain ⟨z,hz⟩ := pivot
  let g (n : ℕ) (x : G) := if x = 1 then (1 : G) else if f n x = 1 then z else f n x
  have same (x : G) : ∀ᶠ n in atTop, g n x = f n x := by
    by_cases hx : x = 1
    · subst x
      filter_upwards [unit] with n hn
      simp [g,hn]
    · filter_upwards [ne x hx] with n hn
      simp [g,hx,hn]
  have one (n : ℕ) : g n 1 = 1 := by simp [g]
  have faithful (n : ℕ) (x : G) : g n x = 1 ↔ x = 1 := by
    by_cases hx : x = 1
    · simp [hx,one]
    · simp [g,hx]
      split
      · exact hz x hx
      · assumption
  let K (n : ℕ) (x : G) :=
    if J n x 1 = some 1 ∧ J n x (g n x)⁻¹ = some (g (n+1) x)⁻¹ then J n x
    else fun t => if t = 1 then some 1 else some (g (n+1) x)⁻¹
  have coherent (x : G) : ∀ᶠ n in atTop,
      g n x = f n x ∧ g (n+1) x = f (n+1) x ∧ K n x = J n x := by
    filter_upwards [same x,(tendsto_add_atTop_nat 1).eventually (same x),
      start x,back x] with n h0 h1 hs hb
    refine ⟨h0,h1,?_⟩
    exact ite_eq_left ⟨hs,by rw [h0,h1,hb]⟩
  refine ⟨⟨g,?_,one,?_,?_,K,?_,?_,?_⟩⟩
  · intro n
    apply (((fin n).insert z).insert 1).subset
    rintro _ ⟨x,rfl⟩
    unfold g
    split_ifs <;> simp
  · exact fun x hx => Eventually.of_forall fun n => mt (faithful n x).mp hx
  · intro x y
    filter_upwards [same x,same y,same (x*y),mul x y] with n hx hy hxy hm
    rw [hx,hy,hxy,hm]
  · intro n x
    unfold K
    split
    · next h => exact h.1
    · simp
  · intro n x
    unfold K
    split
    · next h => exact h.2
    · by_cases hx : x = 1
      · simp [hx,one]
      · simp [faithful,hx]
  · intro S
    have hS : ∀ᶠ n in atTop, ∀ x ∈ S,
        g n x = f n x ∧ g (n+1) x = f (n+1) x ∧ K n x = J n x :=
      S.finite_toSet.eventually_all.mpr fun x _ => coherent x
    filter_upwards [good S,hS] with n h hn
    obtain ⟨r,hr⟩ := h
    refine ⟨r,fun x hx y hy d hd hyd hxy => ?_⟩
    rw [(hn x hx).2.2, (hn _ hyd).1, (hn d hd).1, (hn y hy).2.1]
    exact hr x hx y hy d hd hyd hxy

end Martin

end MANormal

section MAGlue

namespace Martin
open Filter

/-- Compatible conditions that cover every finite support to arbitrary height
determine a sequence of finite-range maps and transfers. -/
theorem assemble {G : Type} [Group G] {A : Set G} (D : Set (Condition A))
    (direct : ∀ p ∈ D, ∀ q ∈ D, ∃ r ∈ D, r.Extends p ∧ r.Extends q)
    (dense : ∀ S : Finset G, ∀ n : ℕ, ∃ p ∈ D, S ⊆ p.S ∧ n ≤ p.h) :
    Nonempty (Scheme G) := by
  classical
  have source (n : ℕ) (x : G) : ∃ p ∈ D, x ∈ p.S ∧ n < p.h := by
    obtain ⟨p,hp,hs,hn⟩ := dense {x} (n+1)
    exact ⟨p,hp,hs (by simp),hn⟩
  choose p hp hs hn using source
  let f (n : ℕ) (x : G) := (p n x).F n x
  let J (n : ℕ) (x : G) := (p n x).J n x
  have agreeF {q : Condition A} (hq : q ∈ D) (n : ℕ) (h : n ≤ q.h) (x : G) (hx : x ∈ q.S) :
      f n x = q.F n x := by
    obtain ⟨r,_,hr,hq'⟩ := direct _ (hp n x) _ hq
    exact congrArg Subtype.val ((hr.values n (hn n x).le x (hs n x)).symm.trans
      (hq'.values n h x hx))
  have agreeJ {q : Condition A} (hq : q ∈ D) (n : ℕ) (h : n < q.h) (x : G) (hx : x ∈ q.S) :
      J n x = q.J n x := by
    obtain ⟨r,_,hr,hq'⟩ := direct _ (hp n x) _ hq
    exact congrArg read ((hr.tables n (hn n x) x (hs n x)).symm.trans (hq'.tables n h x hx))
  have fin (n : ℕ) : (Set.range (f n)).Finite := by
    obtain ⟨q,hq,_,h⟩ := dense ∅ n
    apply ((q.B n).finite_toSet.image Subtype.val).subset
    rintro _ ⟨x,rfl⟩
    obtain ⟨r,_,hr,hq'⟩ := direct _ (hp n x) _ hq
    refine ⟨(p n x).f n x, ?_, rfl⟩
    change (p n x).f n x ∈ q.B n
    rw [← hq'.widths n h, hr.widths n (hn n x).le]
    exact (p n x).bound n (hn n x).le x (hs n x)
  have approx (S : Finset G) : ∀ᶠ n in atTop,
      Exact S (f n) ∧ Ordered S (f n) (f (n+1)) (J n) ∧
      (∀ x ∈ S, J n x 1 = some 1) ∧
      (∀ x ∈ S, J n x (f n x)⁻¹ = some (f (n+1) x)⁻¹) := by
    obtain ⟨q,hq,hS,_⟩ := dense S 0
    filter_upwards [eventually_ge_atTop q.h] with n h
    obtain ⟨t,ht,_,hT⟩ := dense ∅ (n+1)
    obtain ⟨r,hr,hrq,hrt⟩ := direct _ hq _ ht
    have bound : n < r.h := hT.trans hrt.height
    have ex := hrq.exactAt n h bound.le
    obtain ⟨⟨rank,ord⟩,st,bk⟩ := hrq.steps n h bound
    have v0 (x : G) (hx : x ∈ S) := agreeF hr n bound.le x (hrq.sub (hS hx))
    have v1 (x : G) (hx : x ∈ S) := agreeF hr (n+1) bound x (hrq.sub (hS hx))
    have jt (x : G) (hx : x ∈ S) := agreeJ hr n bound x (hrq.sub (hS hx))
    refine ⟨⟨(agreeF hr n bound.le 1 r.one).trans ex.unit,?_,?_⟩,⟨rank,?_⟩,?_,?_⟩
    · intro x hx y hy eq
      rw [v0 x hx,v0 y hy] at eq
      exact ex.inj (hS hx) (hS hy) eq
    · intro x hx y hy hxy
      rw [v0 _ hxy,v0 _ hx,v0 _ hy]
      exact ex.mul x (hS hx) y (hS hy) (hS hxy)
    · intro x hx y hy d hd hyd hyx
      rw [jt _ hx,v0 _ hyd,v0 _ hd,v1 _ hy]
      exact ord x (hS hx) y (hS hy) d (hS hd) (hS hyd) hyx
    · intro x hx
      rw [jt _ hx]
      exact st x (hS hx)
    · intro x hx
      rw [jt _ hx,v0 _ hx,v1 _ hx]
      exact bk x (hS hx)
  apply normalize f J fin
  · exact (approx ∅).mono fun _ h => h.1.unit
  · intro x hx
    filter_upwards [approx {x,1}] with n h
    intro he
    apply hx
    exact h.1.inj (by simp) (by simp) (he.trans h.1.unit.symm)
  · intro x y
    filter_upwards [approx {x,y,x*y}] with n h
    exact h.1.mul x (by simp) y (by simp) (by simp)
  · exact fun x => (approx {x}).mono fun _ h => h.2.2.1 x (by simp)
  · exact fun x => (approx {x}).mono fun _ h => h.2.2.2 x (by simp)
  · exact fun S => (approx S).mono fun _ h => h.2.1

end Martin

end MAGlue

section MAPrinciple

/-!
# Martin's principle for a specified number of dense sets

A smaller condition is stronger. A nonempty downward-directed set meeting
the dense sets suffices, since taking its upward closure gives a filter.
Passing from partial orders to preorders uses the antisymmetrization.
-/

namespace Martin

/-- Martin's principle for at most κ many dense sets. -/
def MA (κ : Cardinal.{0}) : Prop :=
  ∀ (P : Type) [PartialOrder P] [Nonempty P],
    (∀ t : Set P, ¬ t.Countable → ∃ p ∈ t, ∃ q ∈ t, p ≠ q ∧ ∃ r, r ≤ p ∧ r ≤ q) →
    ∀ (ι : Type), Cardinal.mk ι ≤ κ →
    ∀ D : ι → Set P, (∀ i p, ∃ q ∈ D i, q ≤ p) →
    ∃ F : Set P, F.Nonempty ∧
      (∀ p ∈ F, ∀ q ∈ F, ∃ r ∈ F, r ≤ p ∧ r ≤ q) ∧ ∀ i, ∃ p ∈ F, p ∈ D i

theorem for_preorders {κ : Cardinal.{0}} (ma : MA κ) (P : Type) [Preorder P] [Nonempty P]
    (ccc : ∀ t : Set P, ¬ t.Countable → ∃ p ∈ t, ∃ q ∈ t, p ≠ q ∧ ∃ r, r ≤ p ∧ r ≤ q)
    (ι : Type) (size : Cardinal.mk ι ≤ κ) (D : ι → Set P)
    (dense : ∀ i p, ∃ q ∈ D i, q ≤ p) :
    ∃ F : Set P, (∀ p ∈ F, ∀ q ∈ F, ∃ r ∈ F, r ≤ p ∧ r ≤ q) ∧ ∀ i, ∃ p ∈ F, p ∈ D i := by
  let Q := Antisymmetrization P (· ≤ ·)
  let π : P → Q := toAntisymmetrization (· ≤ ·)
  let s : Q → P := ofAntisymmetrization (· ≤ ·)
  have rep (a : Q) : π (s a) = a := toAntisymmetrization_ofAntisymmetrization _ _
  have ord (a b : P) : π a ≤ π b ↔ a ≤ b := toAntisymmetrization_le_toAntisymmetrization_iff
  let : Nonempty Q := Nonempty.map π inferInstance
  have cc : ∀ t : Set Q, ¬ t.Countable →
      ∃ p ∈ t, ∃ q ∈ t, p ≠ q ∧ ∃ r, r ≤ p ∧ r ≤ q := by
    intro t ht
    have hs : ¬ (s '' t).Countable := by
      intro h
      apply ht
      apply (h.image π).mono
      intro a ha
      exact ⟨s a,⟨a,ha,rfl⟩,rep a⟩
    obtain ⟨_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,hne,r,hrp,hrq⟩ := ccc _ hs
    refine ⟨p,hp,q,hq,fun h => hne (congrArg s h),π r,?_,?_⟩
    · exact ((ord _ _).mpr hrp).trans_eq (rep p)
    · exact ((ord _ _).mpr hrq).trans_eq (rep q)
  have ds (i : ι) (a : Q) : ∃ q ∈ π '' D i, q ≤ a := by
    obtain ⟨p,hp,h⟩ := dense i (s a)
    exact ⟨π p,⟨p,hp,rfl⟩,((ord _ _).mpr h).trans_eq (rep a)⟩
  obtain ⟨B,_,direct,meet⟩ := ma Q cc ι size (fun i => π '' D i) ds
  refine ⟨π ⁻¹' B,?_,?_⟩
  · intro p hp q hq
    obtain ⟨a,ha,hp',hq'⟩ := direct (π p) hp (π q) hq
    refine ⟨s a,?_,(ord _ _).mp ?_,(ord _ _).mp ?_⟩
    · exact Set.mem_preimage.mpr (by rw [rep]; exact ha)
    · exact (rep a).trans_le hp'
    · exact (rep a).trans_le hq'
  · intro i
    obtain ⟨_,ha,p,hp,rfl⟩ := meet i
    exact ⟨p,ha,hp⟩

end Martin

end MAPrinciple

section MAForce

namespace Martin
open Classical Cardinal
noncomputable section
variable {G : Type} [Group G] {A : Set G}
namespace Condition

theorem initial (b : Book A) : Nonempty (Condition A) := by
  let z : A := ⟨1,b.one⟩
  refine ⟨⟨{1},by simp,by simp,0,fun _ => {z},fun _ _ => z,fun _ _ => ∅,
    fun _ _ _ _ => Finset.mem_singleton_self _,?_,?_,?_⟩⟩
  · rfl
  · intro x hx y hy _
    exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
  · intro _ _ _ _ _
    exact (one_mul (1 : G)).symm

theorem enlarge (b : Book A) (S : Finset G) (p : Condition A) :
    ∃ q : Condition A, S ⊆ q.S ∧ q.h = p.h+1 ∧ q ≤ p := by
  let T := S ∪ p.S
  let U := T ∪ T.image Inv.inv
  have iv : ∀ x ∈ U, x⁻¹ ∈ U := by
    intro x hx
    rcases Finset.mem_union.mp hx with e|e
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ e)
    · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp e
      rw [inv_inv]
      exact Finset.mem_union_left _ hd
  have i : p.S ⊆ U := fun _ hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have h : p.Together p (p.S ∩ p.S) :=
    ⟨rfl,fun _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ => ⟨Iff.rfl,fun _ => rfl⟩⟩
  obtain ⟨r,hr,_,eq,height⟩ := join b p p h U i i iv
  refine ⟨r,?_,height,hr⟩
  rw [← eq]
  exact fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)

theorem dense (b : Book A) (S : Finset G) (n : ℕ) (p : Condition A) :
    ∃ q : Condition A, (S ⊆ q.S ∧ n ≤ q.h) ∧ q ≤ p := by
  induction n with
  | zero =>
    obtain ⟨q,hq,_,le⟩ := enlarge b S p
    exact ⟨q,⟨hq,Nat.zero_le _⟩,le⟩
  | succ n ih =>
    obtain ⟨t,⟨_,hn⟩,le⟩ := ih
    obtain ⟨q,hq,eq,le'⟩ := enlarge b S t
    exact ⟨q,⟨hq,by omega⟩,le'.trans le⟩

end Condition

theorem get_scheme {κ : Cardinal.{0}} (ma : MA κ) (G : Type) [Group G] [Infinite G]
    (size : #G ≤ κ) : Nonempty (Scheme G) := by
  obtain ⟨A,c,u,h⟩ := palette G
  let b : Book A := ⟨c,u,h⟩
  let : Nonempty (Condition A) := Condition.initial b
  let D (i : Finset G × ℕ) := {p : Condition A | i.1 ⊆ p.S ∧ i.2 ≤ p.h}
  have card : #(Finset G × ℕ) ≤ κ := by
    rw [mk_prod,lift_id,lift_id,mk_finset_of_infinite,mk_nat,
      Cardinal.mul_eq_max (aleph0_le_mk G) le_rfl, max_eq_left (aleph0_le_mk G)]
    exact size
  obtain ⟨F,direct,meet⟩ := for_preorders ma _ (Condition.ccc b) _ card D
    (fun i => Condition.dense b i.1 i.2)
  exact assemble F direct fun S n => meet (S,n)

end
end Martin

end MAForce
