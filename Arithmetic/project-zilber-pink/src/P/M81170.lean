import P.M28496

set_option autoImplicit false
noncomputable section
namespace w581521.w441269
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : w719592 r} {s : Finset (w719592 r)} {col I : Finset (Fin r)} {i : Fin r}
variable {𝓜 w832324 : Set (w719592 r)} {I' : Fin 2 → Finset (Fin r)} {β : Finset (w719592 r)} (a : 𝓜 ⊆ w832324) (b : ∀ μ ∈ w832324, μ ∈ 𝓜 ∨ -μ ∈ 𝓜)
include b
theorem pm {P : w719592 r → Prop} (h : ∀ μ ∈ 𝓜, P μ) (k : ∀ μ, P (-μ) → P μ) : ∀ μ ∈ w832324, P μ :=
  fun μ m => (b μ m).elim (h μ) fun e => k μ (h _ e)
include a
theorem w873598.pm (t : w873598 A 𝓜 I I' β) : w873598 A w832324 I I' β := ⟨t.sub, fun v m => (t.w645499 v m).imp_right (And.imp_left fun h =>
  w441269.pm b h (by simp)), fun i v => w441269.pm b (t.w499190 i v) (by simp), fun v => w441269.pm b (t.tr v) fun μ => by
    rw [dotProduct_neg, neg_ne_zero]; exact id, fun i => (t.nd i).imp fun _ => And.imp_left (a ·)⟩
theorem w189047.pm (t : w189047 A 𝓜) : w189047 A w832324 :=
  let ⟨ϖ, s, col, I', β, π, t⟩ := t
  ⟨ϖ, s, col, I', β, π, t.ws, t.w130284.pm a b, w441269.pm b t.mu fun μ ⟨h, n, k⟩ => ⟨by simpa using h, -n - 1, fun i m u v => by
    have := k i m u v
    rw [dotProduct_neg] at this
    omega⟩, t.cd, t.pr, t.cr, fun i => let ⟨n, g, β', c, d⟩ := t.w857745 i
      ⟨n, g, β', c.pm a b, d.w133764, d.ex, d.sep, w441269.pm b d.iso fun μ => by simp only [dotProduct_neg, neg_inj]; exact id⟩⟩

end w581521.w441269
