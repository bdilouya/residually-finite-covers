module

public import Covers.FiniteTests

@[expose] public section

section OmegaBase

namespace Omega
open Filter
structure Scheme (G : Type) [Group G] where
  f : ℕ → G → G
  finite : ∀ n, (Set.range (f n)).Finite
  unit : ∀ n, f n 1 = 1
  ne : ∀ x, x ≠ 1 → ∀ᶠ n in atTop, f n x ≠ 1
  mul : ∀ x y, ∀ᶠ n in atTop, f n (x*y) = f n x * f n y
  r : G → Ordinal.{0}
  low : ∀ x y d, r y ≤ r x → (r (y*d) ≤ r x ↔ r d ≤ r x)
  J : ℕ → G → G → Option G
  start : ∀ n x, J n x 1 = some 1
  back : ∀ n x, J n x (f n x)⁻¹ = some (f (n+1) x)⁻¹
  good : ∀ x d, r d ≤ r x → ∀ᶠ n in atTop, J n x (f n d) = some (f (n+1) d)
  bad : ∀ x d, ¬ r d ≤ r x → ∀ᶠ n in atTop, J n x (f n d) = none
end Omega

end OmegaBase

section OmegaApprox

open Set Cardinal Filter

namespace Omega

abbrev SmallOrd := (Cardinal.aleph.{0} 1).ord.ToType

theorem smallIio (x : SmallOrd) : (Set.Iio x).Countable := by
  apply Set.countable_coe_iff.mp
  apply Cardinal.mk_le_aleph0_iff.mp
  apply Cardinal.lt_aleph_one_iff.mp
  change Cardinal.mk {y : SmallOrd // y < x} < _
  rw [← Ordinal.card_typein x, ← Cardinal.lt_ord]
  simpa only [Ordinal.type_toType] using Ordinal.typein_lt_type LT.lt x

theorem ordinalEmbedding {G : Type} (hc : Cardinal.mk G ≤ Cardinal.aleph 1) :
    Nonempty (G ↪ SmallOrd) := by
  change Cardinal.mk G ≤ Cardinal.mk SmallOrd
  simpa only [SmallOrd, Cardinal.mk_toType, Cardinal.card_ord] using hc

inductive FnSyntax
  | atom : ℕ → FnSyntax
  | neg : FnSyntax → FnSyntax
  | both : FnSyntax → FnSyntax → FnSyntax
  | take : List ℕ → FnSyntax → FnSyntax
  | ex : FnSyntax → FnSyntax
  | top
  deriving Countable

variable {G : Type} (R : ℕ → List G → Prop)

noncomputable def holds : FnSyntax → List G → Prop
  | .atom i, l => R i l
  | .neg p, l => ¬holds p l
  | .both p q, l => holds p l ∧ holds q l
  | .take is p, l => holds p (is.filterMap (fun i => l[i]?))
  | .ex p, l => ∃ y, holds p (y :: l)
  | .top, _ => True

private theorem extract (t u : List G) (ht : ∀ z ∈ t, z ∈ u) :
    ∃ is : List ℕ, ∀ f : G → G, is.filterMap (fun i => (u.map f)[i]?) = t.map f := by
  induction t with
  | nil => exact ⟨[], fun _ => rfl⟩
  | cons y t ih =>
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (ht y (by simp))
    obtain ⟨is,hi⟩ := ih (fun z hz => ht z (by simp [hz]))
    refine ⟨j :: is, fun f => ?_⟩
    rw [List.filterMap_cons]
    simp only [List.getElem?_map, hj, Option.map_some, List.map_cons]
    simpa only [List.getElem?_map] using congrArg (List.cons (f y)) (hi f)

private theorem finiteConjunction (ds : List (FnSyntax × List G)) (u : List G)
    (h : ∀ d ∈ ds, ∀ z ∈ d.2, z ∈ u) :
    ∃ p, ∀ f : G → G, holds R p (u.map f) ↔ ∀ d ∈ ds, holds R d.1 (d.2.map f) := by
  induction ds with
  | nil => exact ⟨.top, by simp [holds]⟩
  | cons d ds ih =>
    obtain ⟨is, hi⟩ := extract d.2 u (h d (by simp))
    obtain ⟨q, hq⟩ := ih (fun a ha => h a (by simp [ha]))
    exact ⟨.both (.take is d.1) q, fun f => by simp only [holds, hi, hq, List.forall_mem_cons]⟩

private theorem subtypeList {s : Set G} {l : List G} (h : ∀ x ∈ l, x ∈ s) :
    ∃ t : List s, t.map Subtype.val = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    obtain ⟨t, ht⟩ := ih (fun z hz => h z (by simp [hz]))
    exact ⟨⟨x,h x (by simp)⟩ :: t, by simp [ht]⟩

private theorem finiteLists {s : Set G} (hs : s.Finite) (n : ℕ) :
    {l : List G | l.length ≤ n ∧ ∀ x ∈ l, x ∈ s}.Finite := by
  let := hs.fintype
  apply ((List.finite_length_le s n).image (List.map Subtype.val)).subset
  rintro l ⟨hl,hle⟩
  obtain ⟨t,rfl⟩ := subtypeList hle
  exact ⟨t, by simpa using hl, rfl⟩

private theorem countableLists {s : Set G} (hs : s.Countable) :
    {l : List G | ∀ x ∈ l, x ∈ s}.Countable := by
  let := hs.to_subtype
  apply (Set.countable_range (List.map (Subtype.val : s → G))).mono
  exact fun _ h => subtypeList h

private noncomputable def number : FnSyntax → ℕ :=
  Classical.choose (Countable.exists_injective_nat FnSyntax)

private theorem number_inj : Function.Injective number :=
  Classical.choose_spec (Countable.exists_injective_nat FnSyntax)

variable [Nonempty G]

private noncomputable def exampleElt (G : Type) [Nonempty G] : G :=
  Classical.choice inferInstance

private noncomputable def witness (p : FnSyntax) (l : List G) : G := by
  classical
  exact if h : ∃ y, holds R p (y :: l) then h.choose else exampleElt G

private theorem witness_ok {p : FnSyntax} {l : List G} (h : ∃ y, holds R p (y :: l)) :
    holds R p (witness R p l :: l) := by
  unfold witness
  rw [dite_eq_left h]
  exact h.choose_spec

private noncomputable def pool (n : ℕ) : ℕ → Set G
  | 0 => {exampleElt G}
  | r+1 => pool n r ∪ ⋃ p ∈ {p | number p ≤ n},
       witness R p '' {l : List G | l.length ≤ n ∧ ∀ x ∈ l, x ∈ pool n r}

private theorem pool_finite (n r : ℕ) : (pool R n r).Finite := by
  induction r with
  | zero => exact Set.finite_singleton _
  | succ r ih =>
    rw [pool]
    apply ih.union
    have ht : {p | number p ≤ n}.Finite :=
      (Set.finite_le_nat n).preimage number_inj.injOn
    exact ht.biUnion fun p _ => (finiteLists ih n).image _

private theorem pool_mono (n : ℕ) : Monotone (pool R n) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [pool]
  exact Set.subset_union_left

private theorem pool_next {p : FnSyntax} {l : List G} {n r : ℕ}
    (hp : number p ≤ n) (hl : l.length ≤ n) (hs : ∀ x ∈ l, x ∈ pool R n r) :
    witness R p l ∈ pool R n (r+1) := by
  rw [pool]
  exact Or.inr (Set.mem_biUnion (show p ∈ {j | number j ≤ n} from hp) ⟨l,⟨hl,hs⟩,rfl⟩)


private def Slim (g : ℕ → G) : Prop :=
  ∀ j : ℕ, ∀ᶠ n : ℕ in atTop, g n ∈ pool R n (n - j)

variable (e : G ↪ SmallOrd)

private def Accepted (f : ℕ → G → G) (s : Set G) : Prop :=
  ∀ p l, (∀ z ∈ l, z ∈ s) → holds R p l →
    ∀ᶠ n in atTop, holds R p (l.map (f n))

private def demands (x : G) : Set (FnSyntax × List G) :=
  {d | (∀ z ∈ d.2, e z ≤ e x) ∧ holds R d.1 d.2}

omit [Nonempty G] in
private theorem demand_enum (x : G) :
    ∃ ds : ℕ → FnSyntax × List G, demands R e x = Set.range ds := by
  apply Set.Countable.exists_eq_range
  · have h : (Iic (e x)).Countable := by
      rw [← Set.Iio_insert]
      exact (smallIio _).insert _
    have ht := countableLists (h.preimage e.injective)
    apply ((Set.countable_univ (α := FnSyntax)).prod ht).mono
    intro d hd
    exact ⟨Set.mem_univ _, hd.1⟩
  · exact ⟨(.top,[]),by simp [demands,holds]⟩

open scoped Classical

private theorem stage_exists (x : G) (g : ℕ → G → G)
    (hs : ∀ y, e y < e x → Slim R (fun n => g n y))
    (ha : Accepted R g {y | e y < e x})
    (ds : List (FnSyntax × List G)) (hd : ∀ d ∈ ds, d ∈ demands R e x)
    (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ y ∈ pool R n (n - j),
      ∀ d ∈ ds, holds R d.1 (d.2.map (Function.update (g n) x y)) := by
  classical
  let l := (ds.flatMap Prod.snd).filter (fun z => decide (e z < e x))
  have hl : ∀ z ∈ l, e z < e x := by
    intro z hz
    exact of_decide_eq_true (List.mem_filter.mp hz).2
  obtain ⟨p,hp⟩ := finiteConjunction R ds (x :: l) (by
    intro d h z hz
    rcases lt_or_eq_of_le ((hd d h).1 z hz) with hlt|heq
    · exact List.mem_cons_of_mem x (List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨d,h,hz⟩, decide_eq_true hlt⟩)
    · exact List.mem_cons.mpr (Or.inl (e.injective heq)))
  have ht : holds R (.ex p) l := by
    rw [holds]
    refine ⟨x, ?_⟩
    simpa using (hp id).mpr (fun d h => by simpa using (hd d h).2)
  have hw := ha (.ex p) l hl ht
  have hsl : ∀ᶠ n : ℕ in atTop, ∀ z ∈ l, g n z ∈ pool R n (n - (j+1)) := by
    have hlfin : {z | z ∈ l}.Finite := by simp
    exact (eventually_all_finite hlfin).mpr (fun z hz => hs z (hl z hz) (j+1))
  filter_upwards [hw,hsl,eventually_ge_atTop (number p),eventually_ge_atTop l.length,
    eventually_ge_atTop (j+1)] with n he hn hpn hln hj
  rw [holds] at he
  let y := witness R p (l.map (g n))
  refine ⟨y, ?_, ?_⟩
  · rw [show n-j = n-(j+1)+1 by omega]
    apply pool_next R hpn (by simpa using hln)
    exact List.forall_mem_map.mpr hn
  · apply (hp (Function.update (g n) x y)).mp
    have hm : l.map (Function.update (g n) x y) = l.map (g n) := by
      apply List.map_congr_left
      intro z hz
      exact Function.update_of_ne (fun h => (hl z hz).ne (congrArg e h)) _ _
    rw [List.map_cons, Function.update_self, hm]
    exact witness_ok R he


private theorem extension_exists (x : G) (g : ℕ → G → G) :
    ∃ b : ℕ → G, (∀ n, b n ∈ pool R n n) ∧
    ((∀ y, e y < e x → Slim R (fun n => g n y)) →
     Accepted R g {y | e y < e x} →
     Slim R b ∧ Accepted R (fun n => Function.update (g n) x (b n)) {y | e y ≤ e x}) := by
  classical
  by_cases hh : (∀ y, e y < e x → Slim R (fun n => g n y)) ∧ Accepted R g {y | e y < e x}
  · obtain ⟨ds,hds⟩ := demand_enum R e x
    let part (j : ℕ) := (List.range j).map ds
    have hp (j : ℕ) (d) (hd : d ∈ part j) : d ∈ demands R e x := by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
      rw [hds]
      exact ⟨i,rfl⟩
    let P (n j : ℕ) := ∃ y ∈ pool R n (n - j),
      ∀ d ∈ part j, holds R d.1 (d.2.map (Function.update (g n) x y))
    have hp0 (n : ℕ) : P n 0 := by
      refine ⟨exampleElt G,pool_mono R n (Nat.zero_le (n-0)) ?_, ?_⟩
      · simp [pool]
      · simp [part]
    have hev (j : ℕ) : ∀ᶠ n : ℕ in atTop, P n j :=
      stage_exists R e x g hh.1 hh.2 (part j) (hp j) j
    let j (n : ℕ) := Nat.findGreatest (P n) n
    have hsel (n : ℕ) : P n (j n) := Nat.findGreatest_spec (Nat.zero_le n) (hp0 n)
    have hj (i : ℕ) : ∀ᶠ n : ℕ in atTop, i ≤ j n := by
      filter_upwards [hev i,eventually_ge_atTop i] with n hn hi
      exact Nat.le_findGreatest hi hn
    choose b hb htrue using hsel
    refine ⟨b, fun n => pool_mono R n (Nat.sub_le _ _) (hb n),fun _ _ => ⟨?_,?_⟩⟩
    · intro i
      filter_upwards [hj i] with n hn
      exact pool_mono R n (Nat.sub_le_sub_left hn _) (hb n)
    · intro p l hl ht
      have hd : (p,l) ∈ demands R e x := ⟨hl,ht⟩
      rw [hds] at hd
      obtain ⟨i,hi⟩ := hd
      filter_upwards [hj (i+1)] with n hn
      exact htrue n (p,l) (List.mem_map.mpr ⟨i,List.mem_range.mpr hn,hi⟩)
  · exact ⟨fun _ => exampleElt G, fun n => pool_mono R n (Nat.zero_le n)
      (by simp [pool]),fun hs ha => (hh ⟨hs,ha⟩).elim⟩

omit [Nonempty G] in
private theorem union_accepted (f : ℕ → G → G) (s : Set G)
    (h : ∀ y ∈ s, Accepted R f {z | e z ≤ e y}) :
    Accepted R f s := by
  intro p l hl ht
  by_cases hn : l.toFinset.Nonempty
  · obtain ⟨y,hy,hmax⟩ := Finset.exists_max_image l.toFinset e hn
    exact h y (hl y (List.mem_toFinset.mp hy)) p l
      (fun z hz => hmax z (List.mem_toFinset.mpr hz)) ht
  · have : l = [] := by simpa using hn
    simp [this] at ht ⊢
    exact ⟨0,fun _ _ => ht⟩

omit [Nonempty G] in
private theorem accepted_congr (f g : ℕ → G → G) (s : Set G)
    (hfg : ∀ n, ∀ y ∈ s, f n y = g n y) (h : Accepted R g s) :
    Accepted R f s := by
  intro p l hl ht
  filter_upwards [h p l hl ht] with n hn
  rw [List.map_congr_left (g := g n) (fun y hy => hfg n y (hl y hy))]
  exact hn

private noncomputable def extendPrior (x : G) (prior : ∀ y, e y < e x → ℕ → G) :
    ℕ → G → G :=
  fun n y => if h : e y < e x then prior y h n else exampleElt G

private noncomputable def chooseNew (x : G) (prior : ∀ y, e y < e x → ℕ → G) : ℕ → G :=
  (extension_exists R e x (extendPrior e x prior)).choose

include e in
private theorem simultaneous :
    ∃ f : ℕ → G → G, (∀ n, (Set.range (f n)).Finite) ∧ Accepted R f Set.univ := by
  classical
  have wf : WellFounded (fun x y => e x < e y) := WellFounded.onFun wellFounded_lt
  let v := wf.fix (C := fun _ => ℕ → G) (chooseNew R e)
  let f : ℕ → G → G := fun n x => v x n
  have hs (x : G) : (∀ n, v x n ∈ pool R n n) ∧ Slim R (v x) ∧
      Accepted R f {y | e y ≤ e x} := by
    induction x using wf.induction with
    | h x ih =>
      let g := extendPrior e x (fun y _ => v y)
      have hg (n : ℕ) (y : G) (hy : e y < e x) : g n y = f n y := by
        simp [g, extendPrior,hy,f]
      have heq : v x = (extension_exists R e x g).choose :=
        wf.fix_eq (C := fun _ => ℕ → G) (chooseNew R e) x
      have hprev : Accepted R g {y | e y < e x} := by
        apply accepted_congr R g f _ hg
        exact union_accepted R e f _ (fun y hy => (ih y hy).2.2)
      have hslim : ∀ y, e y < e x → Slim R (fun n => g n y) := by
        intro y hy
        have hfun : (fun n => g n y) = v y := funext (fun n => hg n y hy)
        rw [hfun]
        exact (ih y hy).2.1
      have hh := (extension_exists R e x g).choose_spec
      rw [← heq] at hh
      refine ⟨hh.1,(hh.2 hslim hprev).1,?_⟩
      apply accepted_congr R _ _ _ _ (hh.2 hslim hprev).2
      intro n y hy
      rcases lt_or_eq_of_le (show e y ≤ e x from hy) with hlt|heq'
      · rw [Function.update_of_ne (fun h => hlt.ne (congrArg e h))]
        exact (hg n y hlt).symm
      · have h := e.injective heq'
        subst y
        rw [Function.update_self]
  refine ⟨f, fun n => (pool_finite R n n).subset ?_, union_accepted R e f _ (fun y _ => (hs y).2.2)⟩
  rintro _ ⟨x, rfl⟩
  exact (hs x).1 n

theorem approximate (hc : Cardinal.mk G ≤ Cardinal.aleph 1) (R : ℕ → List G → Prop) :
    ∃ f : ℕ → G → G, (∀ n, (Set.range (f n)).Finite) ∧
      ∀ i l, ∀ᶠ n in Filter.atTop, R i (l.map (f n)) ↔ R i l := by
  obtain ⟨a⟩ := ordinalEmbedding hc
  obtain ⟨f,hf,hacc⟩ := simultaneous R a
  refine ⟨f,hf,fun i l => ?_⟩
  by_cases h : R i l
  · filter_upwards [hacc (.atom i) l (by simp) h] with n hn
    exact iff_of_true hn h
  · filter_upwards [hacc (.neg (.atom i)) l (by simp) h] with n hn
    exact iff_of_false hn h

end Omega

end OmegaApprox

section OmegaScheme

namespace Omega
open Filter Set
noncomputable section

variable {G : Type} [Group G]

private lemma countableGenerated {s : Set G} (hs : s.Countable) :
    (Subgroup.closure s : Set G).Countable := by
  let := hs.to_subtype
  let p : FreeGroup s →* G := FreeGroup.lift (fun x : s => x.val)
  have sub : Subgroup.closure s ≤ p.range := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    exact ⟨FreeGroup.of (⟨x,hx⟩ : s), FreeGroup.lift_apply_of⟩
  exact (Set.countable_range p).mono sub

private theorem rankSystem (hc : Cardinal.mk G ≤ Cardinal.aleph 1) :
    ∃ r : G → Ordinal.{0},
       (∀ x, {d | r d ≤ r x}.Countable) ∧
       (∀ x y d, r y ≤ r x → (r (y*d) ≤ r x ↔ r d ≤ r x)) ∧
       (∀ x, r 1 ≤ r x) ∧ (∀ x, r x⁻¹ ≤ r x) := by
  obtain ⟨e⟩ := ordinalEmbedding hc
  let H (a : SmallOrd) := Subgroup.closure (e ⁻¹' Set.Iic a)
  have monoH : Monotone H := by
    intro a b h
    exact Subgroup.closure_mono (preimage_mono (Iic_subset_Iic.mpr h))
  have countH (a : SmallOrd) : (H a : Set G).Countable := by
    apply countableGenerated
    apply Countable.preimage _ e.injective
    rw [← Set.Iio_insert]
    exact (smallIio a).insert _
  have ex (x : G) : {a : SmallOrd | x ∈ H a}.Nonempty :=
    ⟨e x, Subgroup.subset_closure (show e x ≤ e x from le_rfl)⟩
  let level (x : G) : SmallOrd := wellFounded_lt.min _ (ex x)
  have own (x : G) : x ∈ H (level x) := wellFounded_lt.min_mem _ (ex x)
  let r (x : G) : Ordinal.{0} := Ordinal.typein LT.lt (level x)
  have mem (d x : G) : r d ≤ r x ↔ d ∈ H (level x) := by
    unfold r
    rw [Ordinal.typein_le_typein, not_lt]
    exact ⟨fun h => monoH h (own d),
      fun h => WellFoundedLT.min_le (show level x ∈ {a | d ∈ H a} from h)⟩
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (countH (level x)).mono fun d hd => (mem d x).mp hd
  · intro x y d h
    rw [mem, mem]
    exact (H (level x)).mul_mem_cancel_left ((mem y x).mp h)
  · exact fun x => (mem 1 x).mpr (H _).one_mem
  · exact fun x => (mem _ x).mpr ((H _).inv_mem (own x))

private def schemePred (r : G → Ordinal.{0}) : ℕ → List G → Prop
  | 0, [x] => x = 1
  | 1, [x,y] => x = y
  | 2, [x,y,z] => z = x * y
  | 3, [x,y] => r x ≤ r y
  | 4, [x,y] => x = y⁻¹
  | _, _ => False

private theorem groupApprox (hc : Cardinal.mk G ≤ Cardinal.aleph 1) (r : G → Ordinal.{0}) :
    ∃ f : ℕ → G → G,
      (∀ n, (Set.range (f n)).Finite) ∧
      (∀ n x, f n x = 1 ↔ x = 1) ∧
      (∀ x y, ∀ᶠ n in atTop, f n (x*y) = f n x * f n y) ∧
      (∀ x y, ∀ᶠ n in atTop, f n x = f n y ↔ x = y) ∧
      (∀ x y, ∀ᶠ n in atTop, r (f n x) ≤ r (f n y) ↔ r x ≤ r y) ∧
      (∀ x y, ∀ᶠ n in atTop, f n x = (f n y)⁻¹ ↔ x = y⁻¹) := by
  classical
  obtain ⟨g,fin,h⟩ := approximate hc (schemePred r)
  have pivot : ∃ z : G, ∀ x : G, x ≠ 1 → z ≠ 1 := by
    by_cases ht : ∃ z : G, z ≠ 1
    · obtain ⟨z,hz⟩ := ht
      exact ⟨z,fun _ _ => hz⟩
    · exact ⟨1,fun x hx => (ht ⟨x,hx⟩).elim⟩
  obtain ⟨z,hz⟩ := pivot
  let f (n : ℕ) (x : G) := if x = 1 then (1 : G) else if g n x = 1 then z else g n x
  have same (x : G) : ∀ᶠ n in atTop, f n x = g n x := by
    filter_upwards [h 0 [x]] with n hn
    change g n x = 1 ↔ x = 1 at hn
    by_cases hx : x = 1
    · exact (ite_eq_left hx).trans (hn.mpr hx).symm
    · simp only [f, ite_eq_right hx, ite_eq_right (mt hn.mp hx)]
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    apply (((fin n).insert z).insert 1).subset
    rintro _ ⟨x,rfl⟩
    unfold f
    split_ifs <;> simp
  · intro n x
    by_cases hx : x = 1
    · simp [f,hx]
    · simp [f,hx]
      split
      · exact hz x hx
      · assumption
  · intro x y
    filter_upwards [same x, same y, same (x*y), h 2 [x,y,x*y]] with n hx hy hxy hn
    rw [hx,hy,hxy]
    exact hn.mpr rfl
  · intro x y
    filter_upwards [same x, same y, h 1 [x,y]] with n hx hy hn
    rw [hx,hy]
    exact hn
  · intro x y
    filter_upwards [same x, same y, h 3 [x,y]] with n hx hy hn
    rw [hx,hy]
    exact hn
  · intro x y
    filter_upwards [same x, same y, h 4 [x,y]] with n hx hy hn
    rw [hx,hy]
    exact hn

/-- At each stage use the first preimage in a fixed enumeration. -/
private theorem transfer (f : ℕ → G → G)
    (eqv : ∀ x y, ∀ᶠ n in atTop, f n x = f n y ↔ x = y)
    (r : G → Ordinal.{0}) (cnt : ∀ x, {d | r d ≤ r x}.Countable) :
    ∃ u : ℕ → G → G → G,
      ∀ x d, r d ≤ r x → ∀ᶠ n in atTop, u n x (f n d) = f (n+1) d := by
  classical
  choose enum hn using fun x => (cnt x).exists_eq_range ⟨x, le_refl (r x)⟩
  let u (n : ℕ) (x t : G) :=
    if h : ∃ j, f n (enum x j) = t then f (n+1) (enum x (Nat.find h)) else 1
  refine ⟨u, ?_⟩
  intro x d hd
  obtain ⟨j,hj⟩ : d ∈ Set.range (enum x) := (hn x) ▸ (show d ∈ {y | r y ≤ r x} from hd)
  have eventual : ∀ᶠ n in atTop, ∀ i ∈ Set.Iic j, f n (enum x i) = f n d ↔ enum x i = d :=
    (Set.finite_Iic j).eventually_all.mpr fun i _ => eqv (enum x i) d
  filter_upwards [eventual] with n h
  have hit : f n (enum x j) = f n d := congrArg (f n) hj
  have ex : ∃ i, f n (enum x i) = f n d := ⟨j,hit⟩
  unfold u
  rw [dite_eq_left ex]
  exact congrArg (f (n+1)) ((h (Nat.find ex) (Nat.find_min' ex hit)).mp (Nat.find_spec ex))

/-- Finite approximations and rank-controlled partial transfers through the first
uncountable cardinal. -/
theorem get_scheme (G : Type) [Group G] (hc : Cardinal.mk G ≤ Cardinal.aleph 1) :
    Nonempty (Scheme G) := by
  classical
  obtain ⟨r,cnt,low,rone,rinv⟩ := rankSystem hc
  obtain ⟨f,fin,unit,mul,eqv,order,inv⟩ := groupApprox hc r
  obtain ⟨u,hu⟩ := transfer f eqv r cnt
  let J (n : ℕ) (x t : G) : Option G :=
    if t = 1 then some 1
    else if t = (f n x)⁻¹ then some (f (n+1) x)⁻¹
    else if r t ≤ r (f n x) then some (u n x t) else none
  have one (n : ℕ) : f n 1 = 1 := (unit n _).mpr rfl
  have back (n : ℕ) (x : G) : J n x (f n x)⁻¹ = some (f (n+1) x)⁻¹ := by
    by_cases hx : x = 1
    · simp [J,hx,one]
    · simp [J,unit,hx]
  refine ⟨⟨f,fin,one,?_,mul,r,low,J,?_,back,?_,?_⟩⟩
  · exact fun x hx => Eventually.of_forall fun n => mt (unit n x).mp hx
  · intro n x
    simp [J]
  · intro x d hd
    by_cases h1 : d = 1
    · exact Eventually.of_forall fun n => by simp [h1,one,J]
    by_cases hi : d = x⁻¹
    · filter_upwards [inv d x, (tendsto_add_atTop_nat 1).eventually (inv d x)] with n h0 hn
      rw [h0.mpr hi, hn.mpr hi]
      exact back n x
    filter_upwards [hu x d hd, inv d x, order d x] with n hn hin hord
    simp only [J, ite_eq_right (mt (unit n d).mp h1), ite_eq_right (mt hin.mp hi), ite_eq_left (hord.mpr hd), hn]
  · intro x d hd
    have h1 : d ≠ 1 := by rintro rfl; exact hd (rone x)
    have hi : d ≠ x⁻¹ := by rintro rfl; exact hd (rinv x)
    filter_upwards [inv d x, order d x] with n hin hord
    simp only [J, ite_eq_right (mt (unit n d).mp h1), ite_eq_right (mt hin.mp hi), ite_eq_right (mt hord.mp hd)]

end
end Omega

end OmegaScheme
