module
public import P.M35996
public import P.M16620
public import P.M65979
public import P.M73293

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField IsDedekindDomain Module Polynomial w351061 w439130.V.w618655

def w684569 (g : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ g ∧ q.den ≤ g

def w694128 (g : ℕ) (f : ℤ[X]) : Prop := f.natDegree ≤ g ∧ ∀ i, |f.coeff i| ≤ (g : ℤ)

def w436496 (g : ℕ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ g ∧ (discr F).natAbs ≤ g

def w024773 {α : Type} [PseudoMetricSpace α] (g : ℕ) (p q : α) : Prop :=
  ∃ t : ℚ, w684569 g t ∧ dist p q = t

section Field

variable {F : Type} [Field F] [NumberField F]

def w499515 (g : ℕ) (P : F[X]) : Prop := P.natDegree ≤ g ∧ ∀ k, ht (P.coeff k) ≤ g

def w602223 (g : ℕ) (P : MvPolynomial (Fin 2) F) : Prop :=
  P.totalDegree ≤ g ∧ ∀ m, ht (P.coeff m) ≤ g

def w654998 (P : F[X]) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def w757555 (R : Finset F) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : 1 < v.valuation F x ∨ ∃ ρ ∈ R, v.valuation F (x - ρ) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

theorem w499515.mono {g g' : ℕ} {P : F[X]} (h : w499515 g P) (hg : g ≤ g') :
    w499515 g' P :=
  ⟨h.1.trans hg, fun k => (h.2 k).trans (by exact_mod_cast hg)⟩

theorem w602223.mono {g g' : ℕ} {P : MvPolynomial (Fin 2) F} (h : w602223 g P)
    (hg : g ≤ g') : w602223 g' P :=
  ⟨h.1.trans hg, fun k => (h.2 k).trans (by exact_mod_cast hg)⟩

theorem w436496.mono {g g' : ℕ} (h : w436496 g F) (hg : g ≤ g') : w436496 g' F :=
  ⟨h.1.trans hg, h.2.trans hg⟩

end Field

theorem w694128.mono {g g' : ℕ} {f : ℤ[X]} (h : w694128 g f) (hg : g ≤ g') :
    w694128 g' f :=
  ⟨h.1.trans hg, fun k => (h.2 k).trans (by exact_mod_cast hg)⟩

namespace w684569

variable {g g' : ℕ} {a b : ℚ}

theorem mono (h : w684569 g a) (hg : g ≤ g') : w684569 g' a := ⟨h.1.trans hg, h.2.trans hg⟩

theorem w792628 : w684569 g a ↔ Height.mulHeight₁ a ≤ g := by
  rw [Rat.mulHeight₁_eq_max, Nat.cast_le, max_le_iff, w684569]

theorem v207317 (h : w684569 g a) : 1 ≤ g := a.den_pos.trans_le h.2

theorem mul (ha : w684569 g a) (hb : w684569 g' b) : w684569 (g * g') (a * b) := by
  rw [w792628] at *
  refine (Height.mulHeight₁_mul_le a b).trans ?_
  push_cast
  exact mul_le_mul ha hb (Height.mulHeight₁_nonneg b) (Nat.cast_nonneg _)

theorem add (ha : w684569 g a) (hb : w684569 g' b) : w684569 (2 * g * g') (a + b) := by
  rw [w792628] at *
  refine (Height.mulHeight₁_add_le a b).trans ?_
  rw [NumberField.totalWeight_eq_finrank, finrank_self, pow_one]
  push_cast
  gcongr

theorem v480196 (ha : w684569 g a) : w684569 g (-a) := by
  rwa [w792628, Height.mulHeight₁_neg, ← w792628]

theorem v121055 (ha : w684569 g a) (hb : w684569 g' b) : w684569 (2 * g * g') (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.v480196

theorem v308409 (ha : w684569 g a) : w684569 g a⁻¹ := by
  rwa [w792628, Height.mulHeight₁_inv, ← w792628]

theorem v964276 (ha : w684569 g a) (hb : w684569 g' b) : w684569 (g * g') (a / b) := by
  rw [div_eq_mul_inv]
  exact ha.mul hb.v308409

theorem pow (ha : w684569 g a) (k : ℕ) : w684569 (g ^ k) (a ^ k) := by
  rw [w792628] at *
  rw [Height.mulHeight₁_pow]
  push_cast
  exact pow_le_pow_left₀ (Height.mulHeight₁_nonneg a) ha k

theorem w885592 (ha : w684569 g (a ^ 2)) : w684569 g a := by
  rw [w792628] at *
  rw [Height.mulHeight₁_pow] at ha
  nlinarith [Height.one_le_mulHeight₁ a]

theorem natCast (n : ℕ) : w684569 (n + 1) (n : ℚ) := by
  simp [w684569]

end w684569

theorem w024773.mono {α : Type} [PseudoMetricSpace α] {g g' : ℕ} {p q : α}
    (h : w024773 g p q) (hg : g ≤ g') : w024773 g' p q :=
  h.imp fun _ ht => ⟨ht.1.mono hg, ht.2⟩

theorem w024773.symm {α : Type} [PseudoMetricSpace α] {g : ℕ} {p q : α}
    (h : w024773 g p q) : w024773 g q p :=
  h.imp fun _ ht => ⟨ht.1, by rw [dist_comm, ht.2]⟩

def w034933 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  (b + 2) ^ (b + 2) + (b + 1) * ∑ e ∈ Finset.range (b + 1), ∑ H ∈ Finset.range (b + 1),
    ∑ d ∈ Finset.range (b + 1), ∑ n ∈ Finset.range (b + 1), A e H d n

def w128037 (G : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := G^[99 ^ k]

theorem w705422 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : w767388 (w034933 A) := by
  refine ⟨fun b b' h => ?_, fun b => Nat.le_add_right _ _⟩
  have hr : Finset.range (b + 1) ⊆ Finset.range (b' + 1) := Finset.range_mono (by omega)
  have key {u u' : ℕ → ℕ} (hu : ∀ i, u i ≤ u' i) :
      ∑ i ∈ Finset.range (b + 1), u i ≤ ∑ i ∈ Finset.range (b' + 1), u' i :=
    (Finset.sum_le_sum fun i _ => hu i).trans (Finset.sum_le_sum_of_subset hr)
  refine Nat.add_le_add ?_ (Nat.mul_le_mul (by omega)
    (key fun _ => key fun _ => key fun _ => key fun _ => le_rfl))
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem w935743 (A : ℕ → ℕ → ℕ → ℕ → ℕ) {b e H d n : ℕ} (he : e ≤ b) (hH : H ≤ b)
    (hd : d ≤ b) (hn : n ≤ b) : (b + 1) * A e H d n ≤ w034933 A b := by
  have key (u : ℕ → ℕ) {i : ℕ} (hi : i ≤ b) : u i ≤ ∑ j ∈ Finset.range (b + 1), u j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_left _ _)
  exact ((key (A e H d) hn).trans (key (fun d => ∑ n ∈ _, A e H d n) hd)).trans
    ((key (fun H => ∑ d ∈ _, ∑ n ∈ _, A e H d n) hH).trans
      (key (fun e => ∑ H ∈ _, ∑ d ∈ _, ∑ n ∈ _, A e H d n) he))

theorem w119892 (A : ℕ → ℕ → ℕ → ℕ → ℕ) {b e H d n : ℕ} (he : e ≤ b) (hH : H ≤ b)
    (hd : d ≤ b) (hn : n ≤ b) : A e H d n ≤ w034933 A b :=
  le_trans (Nat.le_mul_of_pos_left _ b.succ_pos) (w935743 A he hH hd hn)

def w023618 (G : ℕ → ℕ) : Prop :=
  ∀ (g d : ℕ) (f : ℤ[X]), d ≤ g → w694128 g f → (f.map (Int.castRingHom ℚ)).Separable →
    v084879 (f.map (Int.castRingHom ℚ)) d (1 / ((g : ℝ) + 1)) fun L => L / d + (G g : ℝ)

def w755757 (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℤ[X]), g₀ ≤ g → w694128 g f → (f.map (Int.castRingHom ℚ)).Separable →
    w958199 F (f.map (Int.castRingHom ℚ)) (1 / ((g : ℝ) + 1)) (G g)

def w615954 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : ℤ[X]), w694128 g f → (f.map (Int.castRingHom ℚ)).Separable →
    ∀ a b : ℤ, IsCoprime a b → b * w808530 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((g : ℝ) + 1)) ≤
        (G g : ℝ) * (w856042 (b * w808530 f a b).natAbs : ℝ)

variable {G : ℕ → ℕ}

theorem w360225 {C : ℕ → ℕ → ℕ → ℕ → ℕ} (h : w300303 C)
    (hG : ∀ b, w034933 C b ≤ G b) : w023618 G := by
  intro g d f hd hf hs F _ _ hF x hx
  have := (w119892 C hf.1 le_rfl hd le_rfl).trans (hG g)
  have h' : (C f.natDegree g d g : ℝ) ≤ G g := by exact_mod_cast this
  have h₁ := h f hs g d g hf.2 F hF x hx
  dsimp only at h₁ ⊢
  linarith

theorem w670306 {F : Type} [Field F] [NumberField F] {C : ℕ → ℕ → ℕ → ℕ}
    (h : w114378 F C) (hG : ∀ b, w034933 (fun e H _ n => C e H n) b ≤ G b) (g₀ : ℕ) :
    w755757 F G g₀ := by
  intro g f _ hf hs x hx
  have := (w119892 (fun e H _ n => C e H n) hf.1 le_rfl le_rfl le_rfl).trans (hG g)
  have h' : (C f.natDegree g g : ℝ) ≤ G g := by exact_mod_cast this
  linarith [h f hs g g hf.2 x hx]

theorem w508196 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (h : w295008 A)
    (hG : ∀ b, w034933 A b ≤ G b) {F : Type} [Field F] [NumberField F] {g₀ : ℕ}
    (hF : w436496 g₀ F) : w755757 F G g₀ := by
  intro g f hg hf hs x hx
  have := (w935743 A hf.1 le_rfl (hF.1.trans hg) le_rfl).trans (hG g)
  have h' : ((g : ℝ) + 1) * A f.natDegree g (finrank ℚ F) g ≤ G g := by exact_mod_cast this
  have hD : |(discr F : ℝ)| ≤ g := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hF.2.trans hg
  have hL : Real.log |(discr F : ℝ)| ≤ g := (Real.log_le_self (abs_nonneg _)).trans hD
  have h₁ := h f hs g _ g hf.2 F rfl x hx
  dsimp only at h₁
  nlinarith [Nat.cast_nonneg (α := ℝ) (A f.natDegree g (finrank ℚ F) g)]

theorem w658997 {K : ℕ → ℕ → ℕ → ℕ} (h : w793295 K)
    (hG : ∀ g e, e ≤ g → K e g g ≤ G g) : w615954 G := by
  intro g f hf hs a b hab w713276
  refine (h f hs g g hf.2 a b hab w713276).trans ?_
  gcongr
  exact hG g _ hf.1

end w387988.w206840
