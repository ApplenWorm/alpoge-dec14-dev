import P.M71333

noncomputable section
namespace w439130.v819083
open w439130.V w439130.V.v817492 w439130.w906888 w439130.w906888.w487073
open MvPolynomial w351061 Height w439130.V.w618655 w439130.V.v817492
open w439130.V.w214750.v126221 (subst)
open Fintype (card)
open w439130.v274497 (w588642 w718181 v319926)
variable {F : Type} [Field F]

private theorem w586498 {ι : Type} {P : MvPolynomial ι ℤ} {g g' : ℕ} (h : v992012 g P) (hg : g ≤ g') :
    v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem w666759 {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 : v963597 σ r} {g g' : ℕ}
    (h : 𝓛.v074912 g) (hg : g ≤ g') : 𝓛.v074912 g' :=
  ⟨h.1.trans hg, fun i => w586498 (h.2.1 i) hg, fun i => w586498 (h.2.2 i) hg⟩

private theorem w010388 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : b ≤ G b :=
  calc b ≤ a + b + 2 := by omega
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    _ ≤ G b := hG.2 b

private theorem w488754 [NumberField F] {γ : Type} [Fintype γ] (c₀ : γ → F) : 0 ≤ v319926 c₀ := by
  unfold v319926
  have : 0 ≤ ∑ k, ht (c₀ k) := Finset.sum_nonneg fun k _ => div_nonneg (zero_le_logHeight₁ _) (by positivity)
  linarith

private theorem w638101 {γ ι : Type} (c : γ → F) (f : MvPolynomial ι ℤ) :
    (subst c (rename Sum.inr f : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree ≤ f.totalDegree := by
  have h : subst c (rename Sum.inr f : MvPolynomial (γ ⊕ ι) ℤ) = map (Int.castRingHom F) f := by
    induction f using MvPolynomial.induction_on with
    | C z => simp [subst]
    | add p q hp hq => simp_all [subst]
    | mul_X p i hp => simp_all [subst]
  rw [h]
  exact Finset.sup_mono (support_map_subset _ _)

private theorem v827573 {s r K k y l a : ℕ} (hK : s + r ≤ K) (hk : 0 < k)
    (hl : 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l) (ha : 2 ^ (l + 1) ≤ a) : (s + r + 1) ^ (s + 1) ≤ a := by
  have h1 : (s + r + 1) ^ (s + 1) ≤ (K + 1) ^ (K + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (K + 1) ^ (K + 1) ≤ 2 ^ ((K + 1) ^ 2) := by
    rw [sq, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have h3 : (K + 1) ^ 2 ≤ l :=
    calc (K + 1) ^ 2 ≤ 100 * k * (K + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ 100 * k * (K + 1) ^ 2 * (y + K + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ l := hl
  have h4 : 2 ^ ((K + 1) ^ 2) ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem w356586 : w051854 := by
  intro w630835 a G hG hNF w743664 w188591 F _ _ σ _ _ r K k δ l y g Q 𝓛 c₀ x V A H η hr hs hk hK hρ hy hl ha w277716 w552858 hH w169087 hη hQ
  have hle := w010388 hG
  have w462571 : (card σ + r + 1) ^ (card σ + 1) ≤ a := v827573 hK hk hl ha
  have hcard : card σ ≤ a := (by omega : card σ ≤ card σ + r + 1).trans
    ((Nat.le_self_pow (by omega) _).trans w462571)
  have w774704 := w488754 c₀
  have e₀ : 1 ≤ w697787 F := (w630835 F).1 ▸ ((w630835 F).2 1).1
  have e₁ : w697787 F ≤ η := (w630835 F).1 ▸ (((w630835 F).2 1).2.2 _ ((Nat.one_le_pow _ _ (Nat.succ_pos _)).trans (hG.2 _))).trans hη
  have w152520 : 0 ≤ H := hH ▸ Finset.sum_nonneg fun i _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have w626430 : G (G g) ≤ G^[3] g := hle _
  rcases hNF F σ r 𝓛 c₀ g x V A w462571 (fun i => (hρ i).imp fun f hf => hf.1) w277716 w552858 with hE | hR | hN
  · exact Or.inl hE
  · obtain ⟨w172253, c', A', hS', w336201, hs', hh', w694965⟩ :=
      w188591 F σ r (G g) 𝓛 c₀ x V A _ hcard (w666759 w277716 (hle g)) w552858 hR
    refine Or.inr ⟨w172253, c', A', w666759 hS' w626430, w336201, hs', w694965, hh'.trans ?_⟩
    gcongr
    beta_reduce
    push_cast
    exact le_max_of_le_left (by gcongr)
  · have w795580 : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ := fun i => by
      obtain ⟨f, hf, hfd⟩ := hρ i
      rw [hf]
      exact (w638101 _ _).trans hfd
    have hsum : ∑ i, ht (x i) ≤ K * H := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
      nlinarith
    have hR := w743664 F σ r 𝓛 c₀ K k δ l y (G g) Q x V A H _ hr hs hk hK w795580 hy hl ha (w666759 w277716 (hle g)) w552858 hN
      (le_trans (by
        rw [mul_assoc]
        push_cast
        exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left e₁ (by positivity : (0 : ℝ) ≤ 2 ^ G g)])
          (by positivity)) hQ) hsum w169087
    obtain ⟨w172253, c', A', hS', w336201, hs', hh', w694965⟩ :=
      w188591 F σ r (G (G g)) 𝓛 c₀ x V A _ hcard (w666759 w277716 ((hle g).trans (hle _))) w552858 hR
    refine Or.inr ⟨w172253, c', A', hS', w336201, hs', w694965, hh'.trans ?_⟩
    have : 0 ≤ H / ((Q : ℝ) + 1) := by positivity
    gcongr
    · exact le_rfl
    · exact le_max_right _ _

end w439130.v819083
