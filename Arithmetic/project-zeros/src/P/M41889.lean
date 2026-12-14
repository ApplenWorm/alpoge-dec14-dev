module

public import P.M07138

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w151795

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

variable {w : w883580.w178017}

def w974497 {Γ ι : Type} [Fintype Γ] [Fintype ι] (F : ι → w889322 w Γ) : w889322 w Γ :=
  (Finset.univ.toList.map F).foldr add v665726

private theorem w155344 {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ'] {f : Γ → Δ}
    (hf : v527728 f) (g : Δ ≃ Δ') : v527728 (g ∘ f) := by
  intro c
  have h1 : Nat.card {x // (g ∘ f) x = c} = Nat.card {x // f x = g.symm c} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by
      simp only [Function.comp_apply]
      exact (Equiv.eq_symm_apply g).symm)
  rw [h1, ← Fintype.card_congr g]
  exact hf _

private theorem w840341 {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G]
    [Fintype H] (f : G →+ H) (hf : Function.Surjective f) : v527728 f := by
  intro c
  obtain ⟨x₀, hx₀⟩ := hf c
  have h1 : Nat.card {x // f x = c} = Nat.card f.ker := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1 - x₀, by simp [AddMonoidHom.mem_ker, x.2, hx₀]⟩
        invFun := fun y => ⟨y.1 + x₀, by simp [(AddMonoidHom.mem_ker).1 y.2, hx₀]⟩
        left_inv := fun x => by ext; simp
        right_inv := fun y => by ext; simp }
  have h2 : f.ker.index = Fintype.card H := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top_of_surjective f hf, AddSubgroup.card_top,
      Nat.card_eq_fintype_card]
  rw [h1, ← h2, AddSubgroup.card_mul_index, Nat.card_eq_fintype_card]

def proj {σ : Type} {Q : σ → ℕ} (α : σ) (X : Box Q) : ZMod (Q α) := X α

theorem w370506 {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] (α : σ) :
    v527728 (proj (Q := Q) α) := by
  show v527728 (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) α : Box Q → ZMod (Q α))
  refine w840341 _ fun c => ⟨Pi.single α c, by simp⟩

def w208934 {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : w561867 Pl w776805 σ) {Q : σ → ℕ} (a : ℕ) (π : Pl) (X' : Box (e.w342685 a Q)) :
    ZMod (Q (e.lo π)) :=
  ((e.w146183 a X' π : ℕ) : ZMod (Q (e.lo π)))

theorem w550591 {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : w561867 Pl w776805 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.w342685 a Q α)] (ha : e.w077896 a Q) (π : Pl) : v527728 (w208934 e (Q := Q) a π) := by
  classical
  have : NeZero a := ⟨by have := ha.1; omega⟩
  have hlo : e.w342685 a Q (e.lo π) = Q (e.lo π) / a := by simp [w561867.w342685, w561867.lo]
  have w974735 : e.w342685 a Q (e.up π) = a * Q (e.up π) := by simp [w561867.w342685, w561867.up]
  have w713276 : e.lo π ≠ e.up π := by simp [w561867.up, w561867.lo]
  have hdvd : a ∣ e.w342685 a Q (e.up π) := w974735 ▸ dvd_mul_right a _
  let h : Box (e.w342685 a Q) →+ ZMod (e.w342685 a Q (e.lo π)) × ZMod a :=
    (Pi.evalAddMonoidHom (fun β => ZMod (e.w342685 a Q β)) (e.lo π)).prod
      ((ZMod.castHom hdvd (ZMod a)).toAddMonoidHom.comp
        (Pi.evalAddMonoidHom (fun β => ZMod (e.w342685 a Q β)) (e.up π)))
  have hs : Function.Surjective h := by
    rintro ⟨x, r⟩
    refine ⟨Pi.single (e.lo π) x + Pi.single (e.up π) ((r.val : ℕ) : ZMod (e.w342685 a Q (e.up π))), ?_⟩
    simp [h, w713276, w713276.symm]
  let w586492 : ZMod (e.w342685 a Q (e.lo π)) × ZMod a → ZMod (Q (e.lo π)) :=
    fun p => ((a * p.1.val + p.2.val : ℕ) : ZMod (Q (e.lo π)))
  have hQ : Q (e.lo π) / a * a = Q (e.lo π) := Nat.div_mul_cancel (ha.2 π)
  have hinj : Function.Injective w586492 := by
    rintro ⟨x, r⟩ ⟨x', r'⟩ hxy
    have hx : x.val < Q (e.lo π) / a := hlo ▸ ZMod.val_lt x
    have hx' : x'.val < Q (e.lo π) / a := hlo ▸ ZMod.val_lt x'
    have hr : r.val < a := ZMod.val_lt r
    have hr' : r'.val < a := ZMod.val_lt r'
    have hb : ∀ (u v : ℕ), u < Q (e.lo π) / a → v < a → a * u + v < Q (e.lo π) := by
      intro u v hu w573381
      calc a * u + v < a * (u + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ a * (Q (e.lo π) / a) := Nat.mul_le_mul_left _ hu
        _ = Q (e.lo π) := by rw [Nat.mul_comm]; exact hQ
    have h1 := congrArg ZMod.val hxy
    simp only [w586492, ZMod.val_natCast, Nat.mod_eq_of_lt (hb _ _ hx hr),
      Nat.mod_eq_of_lt (hb _ _ hx' hr')] at h1
    have e2 : r.val = r'.val := by
      have := congrArg (· % a) h1
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] using this
    have e1 : x.val = x'.val := by
      have ha0 : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
      have := congrArg (· / a) h1
      simpa [Nat.mul_add_div ha0, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr'] using this
    exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)
  have hcard : Fintype.card (ZMod (e.w342685 a Q (e.lo π)) × ZMod a) = Fintype.card (ZMod (Q (e.lo π))) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, hlo, hQ]
  have hbij : Function.Bijective w586492 := (Fintype.bijective_iff_injective_and_card w586492).2 ⟨hinj, hcard⟩
  have w990265 : w208934 e (Q := Q) a π = Equiv.ofBijective w586492 hbij ∘ h := by
    funext X
    simp only [w208934, w561867.w146183, Function.comp_apply, Equiv.ofBijective_apply, w586492, h,
      AddMonoidHom.prod_apply, AddMonoidHom.coe_comp, Pi.evalAddMonoidHom_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [w990265]
  exact w155344 (w840341 h hs) _

def w655110 {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype w776805] (e : w561867 Pl w776805 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.w342685 a Q α)] (ha : e.w077896 a Q) (J' : ∀ α, w889322 w (ZMod (e.w342685 a Q α)))
    (w757713 : ∀ π, w889322 w (ZMod (Q (e.lo π)))) : w889322 w (Box (e.w342685 a Q)) :=
  add (w974497 fun π => add (v663963 (proj (e.up π)) (w370506 _) (J' (e.up π)))
      (v663963 (w208934 e a π) (w550591 e ha π) (w757713 π)))
    (w974497 fun i => v663963 (proj (e (Sum.inr i))) (w370506 _) (J' (e (Sum.inr i))))

open Classical in
def w918137 (w : w883580.w178017) (sc : w816080) {k : ℕ} (ν : Fin k → ℤ) (a : ℕ) (wi : ℤ) (t : ℝ≥0)
    (sU w041028 X Y : ℕ → ℝ → ℝ≥0) (δ₀ : ℝ) : Prop :=
  sc.ω.w953472 (1 / 8) (fun P =>
    ∀ E₁ E₂ : w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 (v908891 E₁ E₂) →
      (Function.Injective fun v => ((ν v : ℤ) : w637941 P)) → ((a : ℕ) : w637941 P) ≠ 0 →
      (∀ v, (((a : ℤ) * (wi - ν v) + 1 : ℤ) : w637941 P) ≠ 0) →
      ∀ z : OnePoint (w637941 P) → (w.A.res P).M.F,
        (∀ v, z (((ν v : ℤ) : w637941 P) : OnePoint (w637941 P)) =
          t • (w.v439092 P sc.n sU (fun ω => E₁ ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) ⊞₂
            w.v439092 P sc.n w041028 E₂)) →
        dist (((k : ℝ≥0) * t)⁻¹ • w926984 (P : ℕ)
            (Finset.univ.image fun v => (((ν v : ℤ) : w637941 P) : OnePoint (w637941 P))) z
            ((((wi : ℤ) : w637941 P) + ((a : ℕ) : w637941 P)⁻¹ : w637941 P) : OnePoint (w637941 P)))
          (w.v439092 P sc.n X (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
              (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.v439092 P sc.n Y E₂) ≤ δ₀)

end w920300.w502244.w151795
