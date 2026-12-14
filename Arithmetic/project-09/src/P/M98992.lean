import P.M55803

noncomputable section

namespace w439130.w824234.w725926

open V.w052580

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem w650567 {R S : α → (ℕ → ℂ) → Prop} (h : v750849 R) (e : ∀ a x, R a x ↔ S a x) :
    v750849 S := by
  obtain ⟨E, hE, hR⟩ := h
  exact ⟨E, hE, fun a x => (e a x).symm.trans (hR a x)⟩

theorem w205501 {R S : α → (ℕ → ℂ) → Prop} (h : v310521 R) (e : ∀ a x, R a x ↔ S a x) :
    v310521 S :=
  ⟨w650567 h.1 e, w650567 h.2 fun a x => not_congr (e a x)⟩

theorem w087431 {φ ψ : α → (ℕ → ℂ) → ℂ} (h : v425721 φ) (e : ∀ a x, φ a x = ψ a x) : v425721 ψ := by
  have : φ = ψ := funext fun a => funext fun x => e a x
  exact this ▸ h

theorem w295780 {P : α → Prop} (h : PrimrecPred P) : ComputablePred P := by
  obtain ⟨i, h⟩ := h
  exact ⟨i, h.to_comp⟩

theorem w980219 (dl : w717639) {P : α → Prop} (h : PrimrecPred P) :
    v310521 fun a (_ : ℕ → ℂ) => P a :=
  ⟨dl.pure (w295780 h), dl.pure (w295780 h.not)⟩

theorem w560296 (w344057 : w032250) {φ : β → (ℕ → ℂ) → ℂ} {f : α → β} (h : v425721 φ) (hf : Primrec f) :
    v425721 fun a x => φ (f a) x :=
  w344057.comp h hf.to_comp Computable.snd

theorem w073474 (w344057 : w032250) {n : α → ℕ} (hn : Primrec n) : v425721 fun a (_ : ℕ → ℂ) => (n a : ℂ) := by
  have := w344057.sum (φ := fun (_ : α × ℕ) (_ : ℕ → ℂ) => ((1 : ℤ) : ℂ)) (w344057.int (Computable.const 1))
    (Primrec.list_range.comp hn).to_comp
  exact w087431 this fun a x => by simp

theorem w881087 (w344057 : w032250) {T : α → List ℕ} (hT : Primrec T) :
    v425721 fun (p : α × ℕ) x => v918387 (T p.1) x p.2 :=
  w344057.pick hT.to_comp (w344057.var Computable.snd)

theorem w766932 (cl : w323431) (w344057 : w032250) {Q : α → v107705} (hQ : Primrec Q)
    {φ : α → (ℕ → ℂ) → ℂ} {ψ : α × ℕ → (ℕ → ℂ) → ℂ} (hφ : v425721 φ) (hψ : v425721 ψ) :
    v310521 fun a x => w157996 (Q a) (φ a x) fun i => ψ (a, i) x := by
  have hc := w344057.cons hφ hψ
  have h1 := w344057.eq (w344057.val hQ.to_comp hc) (w344057.int (Computable.const 0))
  have h2 := w344057.not (w344057.eq (w344057.val (cl.deriv.comp (Computable.const 0) hQ.to_comp) hc)
    (w344057.int (Computable.const 0)))
  exact w205501 (w344057.and h1 h2) fun a x => by simp [w157996]

end w439130.w824234.w725926
