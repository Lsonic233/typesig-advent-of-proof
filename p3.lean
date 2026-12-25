import Init.Data.Function
open Function (Surjective)

def ExistsNonFix (A : Type) : Type :=
  {f : A → A // ∀ x : A, x ≠ f x}

-- Challenges

theorem lawvere {A B : Type} (h₁ : ExistsNonFix B) (f : A → A → B) : ¬ Surjective f := by
  intro h
  obtain ⟨d, hd⟩ := h₁
  let g : A → B := fun a => d (f a a)
  obtain ⟨c, hc⟩ := h g
  have fixed : f c c = d (f c c) := by
    calc f c c = g c := by rw[hc]
      _        = d (f c c) := rfl
  exact hd (f c c) fixed


theorem cantor {A : Type} (f : A → A → Bool) : ¬ Surjective f := by
  have h : ExistsNonFix Bool := by
    unfold ExistsNonFix
    refine ⟨fun x => !x, ?_⟩
    simp
  exact lawvere h f
