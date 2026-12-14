module
public import P.M63914
import P.M74183

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w357961.w080701.w063112

namespace w169977
variable (L : w169977)

theorem w627600 (j : ℕ) (hj : j < L.N) :
    w369767 fun ω => ((fun k : Fin L.n => L.X k ω), L.Z ω, L.w007812 j ω, fun i : Fin 0 => (L.w007812 i ω, L.w065886 i ω)) := by
  have h := L.w405995
  let f := AddMonoidHom.mk' (fun x : ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) ×
      ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
      (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀)) =>
      ((x.1, x.2.1, (x.2.2.2 ⟨j, hj⟩).1, fun i : Fin 0 => i.elim0) :
        ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) ×
        ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
        (Fin 0 → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))))
    (fun x y => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => i.elim0))))
  have hf : Function.Surjective f := by
    intro y
    refine ⟨(y.1, y.2.1, 0, Function.update 0 ⟨j, hj⟩ (y.2.2.1, 0)), ?_⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Subsingleton.elim _ _)))
    simp [f]
  have h2 := h.comp (w904530 f hf)
  convert h2 using 1
  funext ω
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))

def w466712 (j : ℕ) (hj : j < L.N) : w169977 where
  q₀ := L.q₀
  b := L.b
  b₀ := L.b₀
  b₁ := L.b₁
  n := L.n
  N := 0
  w773154 := L.w773154
  w137423 := L.w137423
  w903563 := L.w903563
  w142979 := L.w142979
  X := L.X
  Z := L.Z
  R := L.w007812 j
  w007812 := L.w007812
  w065886 := L.w065886
  w405995 := L.w627600 j hj

theorem w077896.w466712 {L : w169977} {c : ℕ} {sc : w816080} {g : w566519} {Lp : ℕ} {t : v298554 g Lp} {G₀ e₀ ε₀ : ℝ}
    (h : L.w077896 c sc g t G₀ e₀ ε₀) (j : ℕ) (hj : j < L.N) : (L.w466712 j hj).w077896 c sc g t G₀ e₀ ε₀ :=
  ⟨h.w654594, h.w993878, h.n_eq, h.w804391, h.card_le, h.w599225, h.w990192, h.w432583, h.w059889, h.w627466, h.size_le, h.w694187,
    h.share, h.w880505, h.w001496, h.w198360, h.w137594⟩

theorem w032374 {k : ℕ} (hk : k < L.n) : w369767 (L.X k) := by
  have h := L.w405995
  let f := (Pi.evalAddMonoidHom (fun k : Fin L.n => ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))
    ⟨k, hk⟩).comp (AddMonoidHom.fst _ (ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
      (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))))
  have hf : Function.Surjective f := fun y => ⟨(Pi.single ⟨k, hk⟩ y, 0), by simp [f]⟩
  exact h.comp (w904530 f hf)

end w169977
end w883580
