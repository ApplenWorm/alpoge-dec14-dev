import P.M03105
import P.M86607
import P.M03432
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w474055
open Matrix w380013 w380013.w559729 w380013.K w380013.X w570399 IsLocalRing
open Lie (v298013)
open w933418 (w940399 v159054 v083616 Over)
open w476069 (G T)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime]
theorem w341533 {w534445 : ℕ} {w531310 : w399838.Y.w632472} {Q : ∀ {n l : ℕ}, w692049.w555103 n l → ℕ → w476069.v574918 l → Prop} (h : w476069.w461842 (w185926 := w534445) (Sₜ := w531310) Q) : w476069.w461842 (w185926 := (Nat.mul 30 (Nat.add (w399838.Y.v836415 1) w534445))) (Sₜ := w531310) fun H c _ => Q H c ⊥ :=
  fun n l H σ => (h n l H σ).v817128 fun _ h => ⟨h.1, fun _ => h.2 ⊥⟩
theorem w278107 (k : w386815 (w185926 := (w399838.Y.v836415 4)) (Sₜ := w399838.Y.w632472.top) w613442) (aut : w476069.w271660) (lang : w476069.w259636) (w368920 : w808606) (w164094 : w645423) (w657326 : w010525) : w526299 := w581521.w380013.w786381.up ( ((w249638 k aut).v873474
    ((w215284 (w341533 lang)).v873474 (w386815.v873474 w368920 (w386815.v873474 w164094 w657326)))).mono fun {D _ p _} e ⟨κ, ⟨_, l₁, lang⟩, ⟨F, f⟩, w164094, w657326⟩ => by
  obtain ⟨-, θ, l, s, sl⟩ := w164094 F f
  have c1 := Nat.coprime_one_left p
  obtain ⟨a₀, m₀, w545084, E₀, w737203⟩ := e.w369873.cover 1 _ c1 (w274052 e)
  obtain ⟨g, hg, e₀⟩ := f.w857745 _ a₀ m₀ _ _ _ w737203
  have e₁ : g⁻¹ * E₀ = w364621 e F := by rw [e₀, ← Matrix.mul_assoc, nonsing_inv_mul _ (w141970 (κ.v271234.w667625 hg).1), Matrix.one_mul]
  obtain ⟨x₀, ε, t, ht, rfl, w814115, w228104, e₂, hs⟩ := w657326 1 c1 a₀ m₀ θ _ E₀ l w545084 _ (w790433 κ.v271234 hg) w737203 (e₁ ▸ s)
  obtain ⟨P₀, hP⟩ := κ.w901181 m₀ κ.w518100 κ.w271016 x₀
  obtain ⟨u, w109143, w144888, du⟩ := hs P₀ hP
  have δ := (κ.w507285 (.id _)).2
  have w173687 : u ∈ T e.H ⊤ := tor δ w109143.1 fun i j h => by_contra fun z => (s.2.2.2.2.1 _ _ z).ne_zero (sub_eq_zero.2 (mul_left_cancel₀ h (by
    simpa [sl, mul_comm] using congrFun₂ du i j)))
  obtain ⟨⟨_, -⟩, -, -, -, -, _, -⟩ := κ.w644784.2 p e.toLoc
  have : IsAdicComplete (maximalIdeal e.W) e.W := κ.w894606 ▸ κ.w518100.2
  obtain ⟨h, hh, e₃⟩ := lang e.W e.w836620 p 1 (v387606 (p := p)).two_le (w638869 κ.w644784 l₁ (.id _) fun _ => trivial) (κ.w894606 ▸ κ.w271016) (w835229 (Λ := ⊤)).1
    (fun i j z => by rw [w826329 (H := e.H) i j z]) _ (w790433 κ.w942977 (w476069.w202949 w173687))
  have w877789 := w157545 κ.w942977 hh
  obtain ⟨h, rfl⟩ := w476069.w358790 (tor δ w877789.1 fun i j z => sub_eq_zero.1 (w877789.2 i j z))
  have c₀ : w697109 e.w836620 P₀ (w237790 p e.H e.μ _) (diagonal h * ε) := w051461 w144888 (by
    obtain ⟨u, rfl⟩ := w476069.w358790 w173687
    rw [w697109, ← one_mul (Matrix.map _ _), ← e₃, mul_one, w237790, commute_diagonal _ u, ← mul_assoc, nonsing_inv_mul_cancel_right _ _ (w433939 w109143),
      commute_diagonal])
  have w519931 := w814493 w877789.1 w814115.1
  have f₀ := w318516 (w885129 h) w228104
  refine ⟨w364621 e (diagonal h * ε) * E₀, ⟨F, _, mul_mem (tor (κ.w507285 (w707046 e)).2 (w468587 w877789.1 (w707046 e)) (by
    rw [diagonal_map (map_zero _)]; exact w826329)) ht, f, by rw [w014189, e₂, ← e₁]; simp only [Matrix.mul_assoc]; rfl⟩,
    fun M w335936 a ha β ξ E ⟨d, cd, hβ⟩ o => ?_⟩
  obtain ⟨a₂, m₂, x₂, η₂, g₂, E₂, w188269, rfl, o₂⟩ := w548916 ha (mul_assoc 3 M _).symm w335936 cd hβ (w035550 w737203) o
  obtain ⟨a₁, m₁, x₁, η₁, g₁, ⟨E₁, u₁⟩, v₁, o₁⟩ := e.w369873.up _ _ w166225 (w335936.mul_left (cd.pow_left 2)) a₀ m₀ _ _ _ w737203
  obtain ⟨c, m, η, η', q, q', ζ, w₁, w₂, rfl, rfl, E', w⟩ := e.w369873.meet _ _ m₁ _ m₂ _ _ _ _ _ u₁ w188269
  have r₁ := mul_one (1 : w427199 D.n ℚ) ▸ κ.comp w166225 w166225 m₁ w₁ o₁
  have r₂ := mul_one β ▸ κ.comp w166225 w166225 m₂ w₂ o₂
  generalize Units.map _ g₁ * q = g₁ at r₁
  generalize Units.map _ g₂ * q' = g₂ at r₂
  obtain ⟨z, rfl⟩ := κ.w503832 m m₀ r₁ v₁
  obtain rfl : z.comp (η.comp η₁) = x₀ := w538527 v₁
  have i := inv_eq_right_inv g₂.mul_inv
  generalize diagonal h * ε = ε₀ at c₀ w519931 f₀ ⊢
  refine ⟨z.comp (η'.comp η₂), ε₀ * g₁.1.map z * g₂⁻¹.1.map z, rfl, w814493 (w814493 w519931 (w179757 (w174498 r₁) z).1)
    (w179757 (i ▸ w860305 (w174498 r₂)) z).1, w318516 (w318516 f₀ (w384863 (w628838 r₁) z))
    (w384863 (i ▸ v165967 (w628838 r₂) (w141970 g₂.isUnit)) z), ?_, fun P hP' => ?_⟩
  · obtain ⟨E₃, s, t⟩ := w121208 κ.v371353 w166225 r₂ w
    rw [w918133 κ.v371353 w166225 s o, Matrix.mul_assoc, t, w918133 κ.v371353 w166225 (w463428 κ.v371353 w166225 r₁ w) w737203]
    change _ * (w364621 e (g₂.1.map z) * _) = _ * (w364621 e (g₁.1.map z) * _)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← w014189, ← w014189, mul_assoc, w137143, mul_one]
  obtain ⟨Q, hQ⟩ := κ.w901181 m κ.w518100 κ.w271016 z
  exact w051461 (w832757 (w308509 z) (κ.w955724 m κ.w518100 κ.w271016 ha cd hβ r₂ hQ hP')) (w051461 (κ.w955724 m κ.w518100 κ.w271016 m₀ c1 w150567 r₁ hQ hP) c₀))
end w581521.w556393.w474055
