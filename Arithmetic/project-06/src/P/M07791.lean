import P.M94776
import P.M01844

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888 w439130.w906888.w042895
open w439130.w000119 (w895243 w701306 w507319 v258190 w798814 w182598 w336478 w911179)
open w439130.w000119.w851393 (w153624)
open w439130.w000119.w851393.w167634 (w282860 w398150 w579604 w786542 w444601 w562369)

private theorem w966769 (q r s l m κ : ℕ) (τ : w667447 r → ℝ) :
    w911179 1 q r s l m κ (τ ∘ w599952 r) 0 =
      (w701306 q s l m + v258190 s l m) * w191924 q r τ - w507319 r s l m * τ w667447.beta := by
  simp only [w911179, w439130.w000119.w191924, w191924, Function.comp_apply, Nat.cast_one, one_mul]
  rfl

theorem w079199 : w996287 := by
  intro w668883 w705414 w593669 w395051 w313416 q s l m κ r k hq hr hl hk p _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀ hn₀ hM h δ hh hδ w640775 τ hτ
  obtain ⟨-, hS2, -⟩ := w562369 (d := 1) (s := s) (l := l) (m := m) (κ := κ) le_rfl hq hr
  obtain ⟨n, w300491, A, h1, h2⟩ := w313416 w668883 w705414 w593669 w395051 q s l m κ r k hq hr hl hk p (w080701.w702044 p) g₀ θ s₀ n₀ M
    hg₀ hθ hs₀ hn₀ hM h δ hh hδ w640775
  have hc : 16 * w153624 q r s l m κ ≤ w336478 1 q r s l m κ := by unfold w153624; omega
  have w960916 : (4 * w153624 q r s l m κ : ℝ) ≤ k := by exact_mod_cast (show 4 * w153624 q r s l m κ ≤ k by omega)
  have hN : (2 * w153624 q r s l m κ : ℝ) + w507319 r s l m + κ ≤ ((w336478 1 q r s l m κ / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * w153624 q r s l m κ + w507319 r s l m + κ ≤ w336478 1 q r s l m κ / 2 by omega)
  have w462405 : ∀ j, w300491 j ∈ w763659 p q s l m κ r k g₀ θ s₀ n₀ M τ 1 := fun j => by
    obtain ⟨-, hd, w060693, hlead⟩ := h2 j
    refine w444601 (j := 0) (γ := w911179 1 q r s l m κ (τ ∘ w599952 r))
      (w282860 hd (by linarith)) ?_ fun _ => w398150 le_sup_left (w579604 w960916) hlead
    rw [w966769]
    exact w060693 τ hτ
  have hy : w199037 p (w049505 r m) (w080701.w702044 p) (X w667447.w136368 ^ w701306 q s l m *
        aeval ![X w667447.w136368, X w667447.v198511] h) =
      w569591 p (w080701.w702044 p) r m w667447.w136368 ^ w701306 q s l m *
        w199037 p (w049505 r m) (w080701.w702044 p) (aeval ![X w667447.w136368, X w667447.v198511] h) := by
    rw [map_mul, map_pow]; rfl
  rw [hy, ← sub_add_cancel (_ * _)
    (∑ j, w569591 p (w080701.w702044 p) r m w667447.beta ^ w507319 r s l m * w300491 j * A j)]
  refine add_mem (w398150 le_sup_right (w579604 (by linarith)) h1) (Submodule.sum_mem _ fun j _ => ?_)
  rw [show w569591 p (w080701.w702044 p) r m w667447.beta ^ w507319 r s l m * w300491 j * A j =
    w300491 j * (w569591 p (w080701.w702044 p) r m w667447.beta ^ w507319 r s l m * A j) by ring]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_left (w462405 j))
    (w282860 (w294710 (w539713 (w786542 m w667447.beta) _) (h2 j).1) ?_)
  simp only [mul_one]
  linarith

end w439130.w906888.w042895.w851393
