import P.M94776
import P.M14841

noncomputable section
namespace w439130.w906888.w042895.w851393
open w357961 w357961.w560388.w846893 MvPolynomial w439130.v896959 w439130.w906888 w439130.w906888.w042895
open w439130.w000119 (w701306 w182598 w336478 w318563 w649541 w839360 w911179)
open w439130.w000119.w851393 (w204510)

theorem w354269 (w668883 : w204510) (w705414 : w109747) (w593669 : w456977) (w395051 : w633485)
    (w313416 : w372347) (w736724 : w996287) (w884265 : w143476) (w878374 : w592909)
    (w498103 : w409051) : w399591 := by
  intro q s l m κ r k hC hq hr hl hk p _ hp g₀ θ s₀ n₀ M hg hθ hs hn hM τ hτ
  have hX : 0 < 100 * 1 * q * r ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
  have hY : 0 < w182598 q m + w839360 s l m + w701306 q s l m + w318563 1 q s l m κ (1 + 1) := by
    unfold w318563 w649541; positivity
  have hSB : w336478 1 q r s l m κ =
      100 * 1 * q * r ^ 4 * (w182598 q m + w839360 s l m + w701306 q s l m + w318563 1 q s l m κ (1 + 1)) := rfl
  have w367731 : r ^ 2 < p := by
    have h1 : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : r ^ 4 ≤ 100 * 1 * q * r ^ 4 := Nat.le_mul_of_pos_left _ (by
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
    have h3 := Nat.le_mul_of_pos_right (100 * 1 * q * r ^ 4) hY
    omega
  have hκ : κ < p := by
    have h1 : κ ≤ w318563 1 q s l m κ (1 + 1) := by
      unfold w318563 w649541
      have : 1 ≤ (8 * 1) ^ (1 + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 := Nat.le_mul_of_pos_left (w182598 q m + w839360 s l m + w701306 q s l m + w318563 1 q s l m κ (1 + 1)) hX
    omega
  obtain ⟨h, δ, w767044, hhom, hδ, hmem⟩ := hC p (w080701.w702044 p) θ (r ^ 2) hθ w367731 hκ
  refine ⟨w701306 q s l m + δ, ?_⟩
  have w058584 : 2 * (w336478 1 q r s l m κ / 2) ≤ k := by omega
  have h0 := w736724 w668883 w705414 w593669 w395051 w313416 q s l m κ r k hq hr hl hk p hp g₀ θ s₀ n₀ M hg hθ hs hn hM h δ hhom hδ
    hmem τ hτ
  have h1 := w878374 w395051 w884265 q s l m κ r k hq hr hk p hp g₀ θ s₀ n₀ M hM h δ w767044 hhom hδ
  obtain ⟨h2, h3⟩ := w498103 q s l m κ r hq hr p (w080701.w702044 p) δ hδ τ hτ
  have key := w439130.A.w287504 (p := p) (K := w080701.w702044 p) (n := m + 1) (k := k) (φ := Unit)
    (rr := fun i => eval₂ (WittVector.map C) (w317477 p (fun _ : w667447 r => m + 1) (w080701.w702044 p))
      (w597723 r (w182598 q m) (w328949 g₀ θ) s₀ n₀ M i)) (τ := τ)
    (γ := w911179 1 q r s l m κ (τ ∘ w599952 r))
    (U := fun j _ => w199037 p _ _ (X (w771717 r j)) ^ w752526 q s l m κ j)
    (F := fun j => if j = 0 then
      w199037 p (w049505 r m) (w080701.w702044 p) (X w667447.w136368 ^ w701306 q s l m * aeval ![X w667447.w136368, X w667447.v198511] h)
      else w199037 p (w049505 r m) (w080701.w702044 p) (X w667447.w136368 ^ (w701306 q s l m + δ)))
    (d := 1) le_rfl w058584 ?_ ?_ ?_
  · exact key
  · exact h0
  · intro j hj f
    obtain rfl : j = 0 := by omega
    exact h1
  · intro j hj1 hj2
    obtain rfl : j = 1 := by omega
    exact ⟨w439130.A.w285398 (by exact_mod_cast hk) h2, h3⟩

end w439130.w906888.w042895.w851393
