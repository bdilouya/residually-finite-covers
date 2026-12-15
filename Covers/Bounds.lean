module

public import Covers.ChangingRanks
public import Covers.Rectangles

@[expose] public section

section MABound

/-!
# Group size under Martin's principle

All set-theoretic assumptions appear as hypotheses. The construction of
models satisfying them is separate from the implications proved here.
-/
namespace Martin
open Cardinal OMA.S_mo_40991 CountableCover

theorem through {κ : Cardinal.{0}} (ma : MA κ) (G : Type) [Group G] (size : #G ≤ κ) :
    ∃ (H : Type) (_ : Group H) (N : Subgroup H) (_ : N.Normal),
      IsResiduallyFinite H ∧ LF N ∧ IsAmenable N ∧ Nonempty (H ⧸ N ≃* G) := by
  cases finite_or_infinite G with
  | inl h => exact countable_cover G
  | inr h =>
    obtain ⟨a⟩ := get_scheme ma G size
    exact cover a

theorem strict {κ : Cardinal.{0}} (ma : MA κ) (G : Type) [Group G]
    (bad : Boundary.Counterexample G) : κ < #G := by
  by_contra! size
  obtain ⟨H,h,N,hn,rf,_,am,e⟩ := through ma G size
  exact bad ⟨H,h,N,hn,rf,am,e⟩

theorem next_lower (ma : MA (Cardinal.aleph 2)) (G : Type) [Group G]
    (bad : Boundary.Counterexample G) : Cardinal.aleph 3 ≤ #G := by
  have h := Order.succ_le_of_lt (strict ma G bad)
  rw [succ_aleph] at h
  exact h

theorem no_minimum_at_two (ma : MA (Cardinal.aleph 2)) : ¬ Grid.Minimum (Cardinal.aleph 2) := by
  rintro ⟨_,G,g,eq,bad⟩
  exact (strict ma G bad).not_ge eq.le

theorem both_implications :
    (𝔠 = (ℵ₁ : Cardinal.{0}) → Grid.Minimum (Cardinal.aleph 2)) ∧
    (MA (Cardinal.aleph 2) → ¬ Grid.Minimum (Cardinal.aleph 2)) :=
  ⟨OmegaAudit.exact_under_CH, no_minimum_at_two⟩

/-- This suffices for the Cohen comparison even when the continuum is larger. -/
theorem order_at_two {I : Type} [Infinite I] [LinearOrder I]
    (size : #I = Cardinal.aleph 2)
    (outside : ¬ @MeasurableSet (I × I) (Grid.Rect I) {z | z.1 < z.2}) :
    Grid.Minimum (Cardinal.aleph 2) := by
  obtain ⟨G,g,eq,bad⟩ := Grid.transfer _ outside
  exact ⟨OmegaAudit.lower, G,g,eq.trans size,bad⟩

end Martin

end MABound
