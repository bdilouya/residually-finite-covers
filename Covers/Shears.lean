module

public import Covers.FiniteTests

@[expose] public section

section OmegaNil

/-!
# Finitely many products of triangular shears

In a product of the additive corrections, a nonzero composite requires
strictly increasing ranks from left to right. There are only finitely many
such words. The permutations lie in the additive span of their composites,
which is finite since every map has additive order at most two.
-/

namespace Omega
variable {E V : Type} [AddCommGroup V]

private def chain (δ : E → V →+ V) : List E → V → V
  | [] => id
  | e :: l => δ e ∘ chain δ l

private theorem finite_span {S : Set (V → V)} (hS : S.Finite) (twice : ∀ v : V, v + v = 0) :
    (AddSubgroup.closure S : Set (V → V)).Finite := by
  let B := AddSubgroup.closure S
  have : AddGroup.FG B := (AddGroup.fg_iff_addSubgroup_fg B).mpr
    ((AddSubgroup.fg_iff B).mpr ⟨S, rfl, hS⟩)
  apply Set.finite_coe_iff.mp
  apply AddCommGroup.finite_of_fg_isAddTorsion B
  intro x
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨2, by decide, ?_⟩
  rw [two_nsmul]
  exact Subtype.ext (funext fun v => twice (x.val v))

theorem finite_action {E V : Type} [Finite E] [AddCommGroup V]
    (twice : ∀ v : V, v + v = 0) (r : E → Ordinal.{0})
    (T : E → Equiv.Perm V) (δ : E → V →+ V)
    (spec : ∀ e v, T e v = v + δ e v)
    (zero : ∀ e f, r f ≤ r e → ∀ v, δ e (δ f v) = 0) :
    (Subgroup.closure (Set.range T) : Set (Equiv.Perm V)).Finite := by
  classical
  let _ := Fintype.ofFinite E
  let W := {l : List E | l.Pairwise (fun e f => r e < r f)}
  have hw : W.Finite := by
    apply (List.finite_length_le E (Fintype.card E)).subset
    intro l hl
    have nd : l.Nodup := List.Pairwise.imp (fun {_ _} h he => (ne_of_lt h) (congrArg r he)) hl
    exact nd.length_le_card
  let B := AddSubgroup.closure (chain δ '' W)
  have stable (e : E) (x : V → V) (hx : x ∈ B) : δ e ∘ x ∈ B := by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      cases l with
      | nil => exact AddSubgroup.subset_closure ⟨[e], by simp [W], rfl⟩
      | cons f l =>
        rcases le_or_gt (r f) (r e) with h | h
        · have eq : δ e ∘ chain δ (f :: l) = 0 :=
            funext fun v => zero e f h (chain δ l v)
          rw [eq]
          exact B.zero_mem
        · have hfl := List.pairwise_cons.mp hl
          have he : e :: f :: l ∈ W := by
            apply List.pairwise_cons.mpr
            refine ⟨?_, hl⟩
            intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact h
            · exact lt_trans h (hfl.1 a ha)
          exact AddSubgroup.subset_closure ⟨_, he, rfl⟩
    | zero =>
      rw [show δ e ∘ (0 : V → V) = 0 from funext fun _ => map_zero _]
      exact B.zero_mem
    | add x y _ _ hx hy =>
      rw [show δ e ∘ (x + y) = δ e ∘ x + δ e ∘ y from funext fun v => map_add _ (x v) (y v)]
      exact B.add_mem hx hy
    | neg x _ hx =>
      rw [show δ e ∘ (-x) = -(δ e ∘ x) from funext fun v => map_neg _ (x v)]
      exact B.neg_mem hx
  have step (e : E) (g : Equiv.Perm V) (hg : (g : V → V) ∈ B) :
      ((T e * g : Equiv.Perm V) : V → V) ∈ B := by
    have eq : ((T e * g : Equiv.Perm V) : V → V) = (g : V → V) + δ e ∘ g :=
      funext fun v => spec e (g v)
    rw [eq]
    exact B.add_mem hg (stable e g hg)
  have inv (e : E) : (T e)⁻¹ = T e := by
    apply inv_eq_of_mul_eq_one_left
    apply Equiv.Perm.ext
    intro v
    change T e (T e v) = v
    rw [spec, spec, map_add, zero e e le_rfl, add_zero, add_assoc, twice, add_zero]
  refine Set.Finite.of_injOn (f := fun g : Equiv.Perm V => (g : V → V)) ?_
    (Set.injOn_of_injective (fun _ _ h => Equiv.Perm.ext (congrFun h)))
    (finite_span (hw.image (chain δ)) twice)
  intro g hg
  change (g : V → V) ∈ B
  change g ∈ Subgroup.closure (Set.range T) at hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact AddSubgroup.subset_closure ⟨[], by simp [W], rfl⟩
  | mul_left t ht g _ hg =>
    obtain ⟨e,rfl⟩ := ht
    exact step e g hg
  | inv_mul_cancel t ht g _ hg =>
    obtain ⟨e,rfl⟩ := ht
    rw [inv]
    exact step e g hg

end Omega

end OmegaNil

section OmegaProduct

/-!
# Simultaneous triangular actions

The same finite set of labels, with the same ranks, acts on every coordinate.
The product of the spaces is again a group of exponent at most two. On that
group the coordinate actions form one triangular system.
-/

namespace Omega

theorem finite_diagonal {E L : Type} [Finite E] {V : L → Type} [∀ i, AddCommGroup (V i)]
    (twice : ∀ i (v : V i), v + v = 0) (r : E → Ordinal.{0})
    (T : E → ∀ i, Equiv.Perm (V i)) (δ : E → ∀ i, V i →+ V i)
    (spec : ∀ e i v, T e i v = v + δ e i v)
    (zero : ∀ e f, r f ≤ r e → ∀ i v, δ e i (δ f i v) = 0) :
    (Subgroup.closure (Set.range T) : Set (∀ i, Equiv.Perm (V i))).Finite := by
  classical
  let act : (∀ i, Equiv.Perm (V i)) →* Equiv.Perm (∀ i, V i) :=
    { toFun := fun g => Equiv.piCongrRight g
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have inj : Function.Injective act := by
    intro g h he
    funext i
    apply Equiv.Perm.ext
    intro v
    have eq := congrArg (fun u : Equiv.Perm (∀ i, V i) => u (Pi.single i v) i) he
    change g i (Pi.single i v i) = h i (Pi.single i v i) at eq
    simpa only [Pi.single_eq_same] using eq
  let D (e : E) : (∀ i, V i) →+ (∀ i, V i) :=
    { toFun := fun x i => δ e i (x i)
      map_zero' := funext fun i => map_zero (δ e i)
      map_add' := fun x y => funext fun i => map_add (δ e i) (x i) (y i) }
  have fin := finite_action (fun v : ∀ i, V i => funext fun i => twice i (v i))
    r (act ∘ T) D (fun e x => funext fun i => spec e i (x i))
    (fun e f h x => funext fun i => zero e f h i (x i))
  apply Set.Finite.of_injOn (f := act) _ inj.injOn fin
  change Subgroup.closure (Set.range T) ≤ (Subgroup.closure (Set.range (act ∘ T))).comap act
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨e, rfl⟩
  exact Subgroup.subset_closure ⟨e, rfl⟩

end Omega

end OmegaProduct
