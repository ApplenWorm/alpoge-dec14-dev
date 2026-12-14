import P.M45289
import P.M76304
set_option autoImplicit false

noncomputable section
open w419881.w688233 MvPolynomial
namespace w675311.E
def w033313.mk (v : ℕ → ℕ) (t : ℕ → ℂ) : w704127 := ⟨v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, fun j => v752736 fun w => w033313.w293067 (v 0) (v 1) (v 2) (v 8) t (.inl (j, w)),
  fun i => w033313.w293067 (v 0) (v 1) (v 2) (v 8) t (.inr (.inl i)), fun i j => w033313.w293067 (v 0) (v 1) (v 2) (v 8) t (.inr (.inr (i, j)))⟩
open w033313 in
theorem w261467 : w806945 → v587365 := by
  intro f P w590779 co E hE
  obtain ⟨L⟩ := f.log
  obtain ⟨G, cG, h⟩ := w156154 L f.tow032377 f.w201059 (fun v t => P (mk v t)) (fun Γ v k E w573381 hk hE =>
    have q := v934469 f.tow032377 Γ (v · 0) (v · 1) (v · 2) (v · 8) (w573381 0) (w573381 2)
    w590779 Γ (fun a => mk (v a) (Γ.arr a)) k (w573381 1) (w573381 2) (w573381 3) (w573381 4) (w573381 5) (w573381 6) (w573381 7) (w573381 8) hk q.1 q.2.1 q.2.2 E hE) (fun v t => co _) hE 9
  refine ⟨G, cG, fun σ ⟨s, N, n, d, a, b, e, T, F, y, g⟩ ⟨l, dg⟩ => ?_⟩
  dsimp only at l dg
  obtain ⟨v, q, k⟩ := h σ (fun i => [σ, s, N, n, d, a, b, e, T].getD i 0) fun i => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp <;> omega
  have e0 : v 0 = σ := q 0 (by omega)
  have e1 : v 1 = s := q 1 (by omega)
  have e2 : v 2 = N := q 2 (by omega)
  have w694113 : v 3 = n := q 3 (by omega)
  have w033666 : v 4 = d := q 4 (by omega)
  have w574061 : v 5 = a := q 5 (by omega)
  have w727708 : v 6 = b := q 6 (by omega)
  have w586233 : v 7 = e := q 7 (by omega)
  have w734877 : v 8 = T := q 8 (by omega)
  clear q l
  subst e0 e1 e2 w694113 w033666 w574061 w727708 w586233 w734877
  obtain ⟨t, rfl, rfl, rfl⟩ := w069986 L f.tow032377 F dg y g
  exact k t
end w675311.E
