module

public import P.M09698
public import P.M44141
public import P.M70242
public import P.M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w098394

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300

section w043370

variable {w : w883580.w178017}

theorem w364406 {κ m N : ℕ} {𝓔 : Finset (w536022 κ m → ℤ)} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    (b : ℤ) (x : w799124 𝓔 N) : Function.Bijective fun A : w231710 (κ := κ) Q => w345773 b A x := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun A A' h => ?_, rfl⟩
  funext α
  have := congrFun h α
  simpa [w345773] using this

theorem w072890 {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] (f : Γ' → Γ) (hf : v527728 f)
    (t : ℕ → w889322 w Γ) (n : ℕ) (X : w131897 → Γ') :
    (w920300.v193216.w774468.v113546 (fun i => v477383.v663963 f hf (t i)) n).Y X =
      (w920300.v193216.w774468.v113546 t n).Y (fun o => f (X o)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (w920300.v193216.w774468.v113546 (fun i => v477383.v663963 f hf (t i)) n).Y X ⊞₂ (t n).Y (fun o => f (X o)) =
      (w920300.v193216.w774468.v113546 t n).Y (fun o => f (X o)) ⊞₂ (t n).Y (fun o => f (X o))
    rw [ih]

def w396704 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (w536022 κ m → ℤ)) (v : v617641) (i' : ℕ) (x : w799124 𝓔 N) :
    ↥(Finset.univ.image fun x : w799124 𝓔 N => w694338 v i' (w877402 𝓔 N x)) :=
  ⟨w694338 v i' (w877402 𝓔 N x), Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩

def w275601 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (w536022 κ m → ℤ)) (v : v617641) (i' : ℕ) (b : ℤ) (α : w536022 κ m)
    (θ : ↥(Finset.univ.image fun x : w799124 𝓔 N => w694338 v i' (w877402 𝓔 N x))) : ℤ :=
  if h : (α.2 : ℕ) ≤ i' then b * θ.1 (α.1, ⟨α.2, h⟩) else 0

theorem w052468 {sc : w816080} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (w536022 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] {q' : w536022 κ m → ℕ} [∀ α, NeZero (q' α)]
    (f : w231710 (κ := κ) Q → ∀ α, ZMod (q' α)) (w766263 : v527728 f)
    (w363119 : Fintype.card (w231710 (κ := κ) Q) = Fintype.card (∀ α, ZMod (q' α)))
    (b : ℤ) (v : v617641) (st : w536022 κ m → ℕ → ℝ → ℝ≥0) (w990159 : ∀ α, w.w514595 sc (q' α) (st α))
    (hinj : ∀ (S : Finset (w536022 κ m)) x, Function.Injective fun A => w332587 f (w345773 (𝓔 := 𝓔) (N := N) b) S A x)
    {p : ℝ} (hp : p ≤ 1 / 4)
    (w120650 : ∀ (A : w131897 → w231710 (κ := κ) Q) (X : w131897 → w799124 𝓔 N), w369767 (v908891 A X) → ∀ α,
      v780494 (fun o => w136914 (fun o => f (w345773 b (A o) (X o)) α) o ≠
        w136914 (fun o => f (A o) α + ((b * v070966 v (fun l => w877402 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (q' α))) o) ≤ p)
    (w069565 : ∀ (A : w131897 → w231710 (κ := κ) Q) (X : w131897 → w799124 𝓔 N), w369767 (v908891 A X) → ∀ α,
      v780494 (fun o => w136914 (fun o => f (A o) α + ((b * v070966 v (fun l => w877402 𝓔 N (X o) (α.1, l)) α.2 : ℤ) :
        ZMod (q' α))) o ≠ b * v070966 v (fun l => w877402 𝓔 N (X o) (α.1, l)) α.2 + w136914 (fun o => f (A o) α) o) ≤
        sc.τ / 4)
    (hrows : ∀ i', ((Finset.univ.image fun x : w799124 𝓔 N => w694338 v i' (w877402 𝓔 N x)).card : ℝ) ≤
      Real.exp sc.T) :
    Le (w345773 (𝓔 := 𝓔) (N := N) b)
      (v477383.v663963 f w766263 (w889322.v361912 fun α => w889322.smul ((m : ℝ≥0) - (α.2 : ℕ)) (w990159 α).tow223076.tow889322))
      (v211162 m v (w877402 𝓔 N))
      (m * (((κ * (m + 1) : ℕ) : ℝ) * (50 * sc.e + (20 * sc.e + 20 * w176568 (2 * p + 2 * sc.τ) sc.T)))) := by
  classical
  set w871030 : ∀ α : w536022 κ m, w889322 w (ZMod (q' α)) := fun α => (w990159 α).tow223076.tow889322 with hKf
  set δ₁ : ℝ := 50 * sc.e + (20 * sc.e + 20 * w176568 (2 * p + 2 * sc.τ) sc.T) with hδ₁
  have w189869 : 0 ≤ δ₁ := by
    have := sc.w126749
    have : 0 ≤ w176568 (2 * p + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
    positivity
  have w998640 : ∀ i' < m, Le (w345773 (𝓔 := 𝓔) (N := N) b) (v477383.v663963 f w766263 (w610803 w871030 i'))
      (w920300.v193216.w774468.w223211 1 fun x => w694338 v i' (w877402 𝓔 N x)) (((κ * (m + 1) : ℕ) : ℝ) * δ₁) := by
    intro i' _
    have h := w790187 (sc := sc) f w766263 w363119 (w345773 b) (w364406 b)
      (Finset.univ.filter fun α : w536022 κ m => (α.2 : ℕ) ≤ i')
      (fun α => if (α.2 : ℕ) ≤ i' then w871030 α else v477383.v665726)
      (fun α hα => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα; simp [hα])
      st w990159 (fun α hα => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα; simp [hα, hKf]; rfl)
      (fun x => w694338 v i' (w877402 𝓔 N x)) (w396704 𝓔 v i')
      (fun x x' => by simp [w396704])
      (by simpa using hrows i') (w275601 𝓔 v i' b) hp (hinj)
      (fun A X w611673 α hα => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
        have := w120650 A X w611673 α
        simpa [w275601, w396704, hα, w694338] using this)
      (fun A X w611673 α hα => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
        have := w069565 A X w611673 α
        simpa [w275601, w396704, hα, w694338] using this)
    refine v477383.w879698 h ?_
    have hc : ((Finset.univ.filter fun α : w536022 κ m => (α.2 : ℕ) ≤ i').card : ℝ) ≤ ((κ * (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [Fintype.card_prod])
    exact mul_le_mul_of_nonneg_right hc w189869
  have hch := w920300.v193216.w774468.w544287 (w364406 b) m w998640
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hch
  have hN1 : v477383.w623087 (w920300.v193216.w774468.v113546 (fun i' => v477383.v663963 f w766263 (w610803 w871030 i')) m)
      (v477383.v663963 f w766263 (w889322.v361912 fun α => w889322.smul ((m : ℝ≥0) - (α.2 : ℕ)) (w871030 α))) 0 := by
    intro X hX
    rw [w072890, dist_comm]
    exact w352499 w871030 _ (v477383.w723595 w766263 X hX)
  have hN2 : v477383.w623087 (w920300.v193216.w774468.v113546 (fun i' => w920300.v193216.w774468.w223211 (w := w) 1
      fun x => w694338 v i' (w877402 𝓔 N x)) m) (v211162 (w := w) m v (w877402 𝓔 N)) 0 := by
    intro X hX
    rw [dist_comm]
    exact w920300.v193216.w774468.w654650 (w := w) m v (w877402 𝓔 N) X hX
  have h3 := v477383.w958393 (v477383.w257263 hch hN1) hN2
  simpa using h3

end w043370

section Main

theorem w323128 : ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ {κ m N : ℕ} [NeZero N] (𝓔 : Finset (w536022 κ m → ℤ)) (w223642 : ℝ),
      (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) →
      (κ : ℝ) * (m + 1) * (1 + Real.log w223642) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], w518834 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ b : ℤ, |(b : ℝ)| * w223642 * (g.β * sc.T) ^ c ≤ Q (Fin.last m) →
    ∀ (n' : ℕ) (𝒥 : Set ℝ) (J : ∀ i, w.w514595 sc (Q i) (Cone.w398937 n' (𝒥.indicator 1))) (v : v617641),
      v = some (-1) ∨ v = some (-2) ∨ v = none →
      Le (w345773 (𝓔 := 𝓔) (N := N) b) (w117314 (κ := κ) J v) (v211162 m v (w877402 𝓔 N)) (w648824.v670591 sc 5) := by
  refine ⟨10, ?_⟩
  intro w sc g hE κ m N _ 𝓔 w223642 w279686 w428159 Q _ hF _ b hb n' 𝒥 J v w573381
  classical
  have w801486 : 0 ≤ w648824.v670591 sc 5 := Real.rpow_nonneg (by linarith [sc.w487912]) _
  by_cases w789389 : ∀ x α, b * w877402 𝓔 N x α = 0
  · refine ⟨w364406 b, fun A X _ => ?_⟩
    have w759487 : (fun o => w345773 (𝓔 := 𝓔) (N := N) b (A o) (X o)) = A := by
      funext o α
      simp [w345773, w789389]
    rw [w759487, dist_self]
    exact w801486
  push_neg at w789389
  obtain ⟨x0, α0, w713276⟩ := w789389
  have hR1 : 1 ≤ w223642 := by
    have h1 : w877402 𝓔 N x0 α0 ≠ 0 := fun h => w713276 (by rw [h, mul_zero])
    have h2 : (1 : ℝ) ≤ |(w877402 𝓔 N x0 α0 : ℝ)| := by
      have : (1 : ℤ) ≤ |w877402 𝓔 N x0 α0| := Int.one_le_abs h1
      exact_mod_cast this
    exact h2.trans (w279686 x0 α0)
  have w169478 : 1 ≤ κ := Nat.pos_of_ne_zero fun h => by subst h; exact α0.1.elim0
  have w594416 : 0 ≤ Real.log w223642 := Real.log_nonneg hR1
  have w538658 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h0 : 0 ≤ (κ : ℝ) * (m + 1) := by positivity
    nlinarith
  obtain ⟨hp, w653026, w032394⟩ := w395716 (c := 10) le_rfl hE w169478 w538658
  have w556183 : 2 / (g.β * sc.T) ^ 10 ≤ sc.τ / 4 := by
    obtain ⟨⟨_, w665466⟩, _, _, w874779, _⟩ := hE.w654594
    have hT : (100 : ℝ) ≤ sc.T := sc.w487912
    have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ (by linarith)) w874779
    have w813904 : 100 * g.β ≤ (g.β * sc.T) ^ 10 := by
      have h1 : 1 ≤ g.β * sc.T := by nlinarith
      calc 100 * g.β ≤ g.β * sc.T := by nlinarith
        _ = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ (g.β * sc.T) ^ 10 := pow_le_pow_right₀ h1 (by norm_num)
    have w869705 : 0 < g.β := by linarith
    have w083854 : 0 < (g.β * sc.T) ^ 10 := by positivity
    rw [div_le_iff₀ w083854]
    have w551961 : 0 ≤ sc.τ := sc.w282656.le
    have h1 : g.β⁻¹ / 4 * (100 * g.β) ≤ sc.τ / 4 * (g.β * sc.T) ^ 10 :=
      mul_le_mul (by linarith) w813904 (by positivity) (by positivity)
    have h2 : g.β⁻¹ / 4 * (100 * g.β) = 25 := by field_simp; norm_num
    linarith
  have hrows := fun v w573381 i' => w974663 hE.w350050 𝓔 hR1 w279686 w428159 v w573381 i'
  have w786804 : 0 ≤ (m : ℝ) / (g.β * sc.T) ^ 10 := by positivity
  refine v477383.w879698 ?_ w032394
  rcases w573381 with rfl | rfl | rfl
  · exact w052468 (v516095 (-1)) (w322240 (w958524 (-1))) rfl b (some (-1))
      (fun _ => Cone.w398937 n' (𝒥.indicator 1)) (fun α => J α.2) (w150209 (-1) b) hp
      (fun A X w611673 α => w238702 w653026 hF (-1) b (by norm_num) w279686 hb A X w611673 α)
      (fun A X w611673 α => (w362567 w653026 hF (-1) b (by norm_num) w279686 hb A X w611673 α).trans w556183)
      (hrows _ (Or.inl rfl))
  · exact w052468 (v516095 (-2)) (w322240 (w958524 (-2))) rfl b (some (-2))
      (fun _ => Cone.w398937 n' (𝒥.indicator 1)) (fun α => J α.2) (w150209 (-2) b) hp
      (fun A X w611673 α => w238702 w653026 hF (-2) b (by norm_num) w279686 hb A X w611673 α)
      (fun A X w611673 α => (w362567 w653026 hF (-2) b (by norm_num) w279686 hb A X w611673 α).trans w556183)
      (hrows _ (Or.inr (Or.inl rfl)))
  · refine w052468 w907778 (w322240 w565681) (Fintype.card_of_bijective w565681) b none
      (fun _ => Cone.w398937 n' (𝒥.indicator 1)) (fun α => J (Fin.rev α.2)) (w978129 b) hp
      (fun A X w611673 α => ?_)
      (fun A X w611673 α => (w229310 w653026 hF b w279686 hb A X w611673 α).trans (le_trans (by
        rw [div_le_div_iff_of_pos_right (by positivity)] <;> norm_num) w556183))
      (hrows _ (Or.inr (Or.inr rfl)))
    refine le_trans (le_of_eq ?_) w786804
    unfold v780494
    rw [show {o | w136914 (fun o => w907778 (w345773 (𝓔 := 𝓔) (N := N) b (A o) (X o)) α) o ≠
        w136914 (fun o => w907778 (A o) α + ((b * v070966 none (fun l => w877402 𝓔 N (X o) (α.1, l)) α.2 : ℤ) :
          ZMod (Q (Fin.rev α.2)))) o} = ∅ from
      Set.eq_empty_of_forall_notMem fun o ho => ho (by simp [w136914, w907778, w345773, v070966])]
    simp

end Main

end w920300.w098394

namespace w920300.Filter.w355086

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w630898 : ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ {κ m N : ℕ} [NeZero N] (𝓔 : Finset (w536022 κ m → ℤ)) (w223642 : ℝ),
      (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) →
      (κ : ℝ) * (m + 1) * (1 + Real.log w223642) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], w518834 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ b : ℤ, |(b : ℝ)| * w223642 * (g.β * sc.T) ^ c ≤ Q (Fin.last m) →
    ∀ (n' : ℕ) (𝒥 : Set ℝ) (J : ∀ i, w.w514595 sc (Q i) (Cone.w398937 n' (𝒥.indicator 1))) (v : v617641),
      v = some (-1) ∨ v = some (-2) ∨ v = none →
      Le (w345773 (𝓔 := 𝓔) (N := N) b) (w117314 (κ := κ) J v) (v211162 m v (w877402 𝓔 N)) (w648824.v670591 sc 5) :=
  w920300.w098394.w323128

end w920300.Filter.w355086
