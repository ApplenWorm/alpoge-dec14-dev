import P.M51156
import P.M75334

noncomputable section
namespace w439130.w777336
open w351061 NumberField MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w121505 w439130.w056610 w439130.w534333 Real
open w439130.v875870 Height
open w439130.w966260.w930355 (v721114)

namespace w263985

private theorem w986511 (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

private theorem w666759 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

private theorem w697877 (x : ℕ) : w719260 2 x = 2 ^ 2 ^ x := rfl

private theorem w242785 (g : ℕ) : g + 1 ≤ depth g := by
  have h : g + 1 ≤ 10 ^ 24 * (g + 2) ^ 2 := by
    have h1 : g + 1 ≤ (g + 2) ^ 2 := by nlinarith
    exact h1.trans (Nat.le_mul_of_pos_left _ (by positivity))
  rw [depth, w697877]
  generalize 10 ^ 24 * (g + 2) ^ 2 = y at h
  exact h.trans ((w986511 y).le.trans (w986511 _).le)

private theorem w939241 (g : ℕ) : g ≤ size (depth g) := by
  have h := w242785 g
  unfold size
  generalize depth g = D at h ⊢
  exact (by omega : g ≤ D).trans ((w986511 D).le.trans (w986511 _).le)

private theorem w219267 (D c : ℕ) (hc : 1 ≤ c) : D + c ^ 3 ≤ 2 ^ (2 ^ 2 ^ (D + c ^ 2) + 1) := by
  have w009678 : c ≤ c ^ 2 := by nlinarith
  have w058356 : D ≤ D * c := Nat.le_mul_of_pos_right _ hc
  have h0 : D + c ^ 3 ≤ (D + c ^ 2) * c := by nlinarith
  generalize hm : D + c ^ 2 = m at h0
  have h1 : D + c ^ 3 ≤ m * m := h0.trans (Nat.mul_le_mul_left _ (by omega))
  have h2 : m * m < 2 ^ (m + m) := by rw [pow_add]; exact Nat.mul_self_lt_mul_self (w986511 m)
  have h3 : m + m ≤ 2 ^ 2 ^ m + 1 := by
    have a := w986511 m
    have b : 2 ^ (m + 1) ≤ 2 ^ 2 ^ m := Nat.pow_le_pow_right two_pos a
    rw [pow_succ] at b
    omega
  exact h1.trans (h2.le.trans (Nat.pow_le_pow_right two_pos h3))

private theorem w730014 (g : ℕ) : depth g + w353121 (g + 1) 3 ≤ v655071 g := by
  unfold v655071 w554587 w353121 size
  exact w219267 _ _ (by omega)

private theorem w693268 (g : ℕ) : 2 ^ (depth g + w353121 (g + 1) 2) ≤ w554587 g := by
  unfold w554587 size
  exact (w986511 _).le

private theorem w493134 (g n : ℕ) (hn : n ≤ g + 1) : (size (depth g) + 2) ^ (n + 3) ≤ w554587 g := by
  unfold w554587 size w353121
  generalize depth g = D
  generalize hc : 1000 * (g + 1 + 1) = c
  have hS : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  have w109726 : 2 ≤ 2 ^ 2 ^ D := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ 2 ^ D := Nat.pow_le_pow_right two_pos hS
  have hb : 2 ^ 2 ^ D + 2 ≤ 2 ^ (2 ^ D + 1) := by rw [pow_succ]; omega
  have w009678 : 2 * (g + 4) ≤ 2 ^ c ^ 2 := by
    have h1 : 2 * (g + 4) ≤ c := by omega
    have h2 : c ≤ c ^ 2 := by nlinarith
    exact h1.trans (h2.trans (w986511 _).le)
  calc (2 ^ 2 ^ D + 2) ^ (n + 3) ≤ (2 ^ (2 ^ D + 1)) ^ (n + 3) := Nat.pow_le_pow_left hb _
    _ = 2 ^ ((2 ^ D + 1) * (n + 3)) := by rw [← pow_mul]
    _ ≤ 2 ^ 2 ^ (D + c ^ 2) := by
      apply Nat.pow_le_pow_right two_pos
      rw [pow_add]
      calc (2 ^ D + 1) * (n + 3) ≤ (2 * 2 ^ D) * (g + 4) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 ^ D * (2 * (g + 4)) := by ring
        _ ≤ 2 ^ D * 2 ^ c ^ 2 := Nat.mul_le_mul_left _ w009678

private theorem w135596 (g n : ℕ) (hn : n ≤ g + 1) : n * (size (depth g) + 1) ≤ 2 ^ w554587 g := by
  have h := w493134 g n hn
  generalize size (depth g) = s at h ⊢
  generalize w554587 g = β at h ⊢
  have h1 : n ≤ (s + 2) ^ n := (w986511 n).le.trans (Nat.pow_le_pow_left (by omega) n)
  have h2 : s + 1 ≤ (s + 2) ^ 3 := (Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _)
  calc n * (s + 1) ≤ (s + 2) ^ n * (s + 2) ^ 3 := Nat.mul_le_mul h1 h2
    _ = (s + 2) ^ (n + 3) := (pow_add _ _ _).symm
    _ ≤ β := h
    _ ≤ 2 ^ β := (w986511 β).le

private theorem w816166 {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} : v721114 2 b P ↔ v992012 b P :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

private theorem w586498 {σ : Type} {b b' : ℕ} (h : b ≤ b') {P : MvPolynomial σ ℤ} (hP : v992012 b P) :
    v992012 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w441432 {σ K : Type} [CommRing K] {y : σ → K} {f : K} {b L : ℕ} (hb : b ≤ size L)
    (h : w854558 b y f) : v686540 2 L y f :=
  let ⟨H, hH, hB, w573381⟩ := h
  ⟨H, hH, w816166.2 (w586498 hb hB), w573381⟩

private theorem w866470 {F : Type} [Field F] (𝒢 : Germ F) {a L k : ℕ} (hs : 𝒢.s ≤ a) (w073567 : a ≤ L)
    (h : ¬ 𝒢.w131981 a 2 L k) : w536890 (size (L + w353121 a k)) (𝒢.z.val ∘ 𝒢.T) := by
  unfold Germ.w131981 at h
  push_neg at h
  obtain ⟨H, hH, hS, w573381⟩ := h hs w073567 le_rfl
  exact ⟨H, hH, w816166.1 hS, w573381⟩

private theorem w556095 {F : Type} [Field F] [NumberField F] (w : w877358 F) : w.bound 1 = 1 := by
  have h : w.norm (((1 : ℕ+) : ℕ) : F) = 1 := by
    rw [PNat.one_coe, Nat.cast_one]
    have h0 : w.norm (1 : F) ≠ 0 := fun h0 => one_ne_zero ((w110534.v627964 w 1).1 h0)
    have h1 := w110534.v750086 w 1 1
    rw [mul_one] at h1
    exact mul_left_cancel₀ h0 (h1.symm.trans (mul_one _).symm)
  simp only [w877358.bound, h, inv_one, max_self]

private theorem v511997 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 1 = 1 := by
  unfold v294081.val
  rw [dif_pos z.A.one_mem]
  exact map_one z.φ

private theorem w032826 (P : Pair) (u : Fin P.n → P.K) : w693344 (fun i => P.w107538 i) u = P.w965591 u := by
  unfold w693344 Pair.w965591
  rw [← Matrix.det_transpose]
  rfl

private theorem w443546 {F : Type} [Field F] [NumberField F] (P : Pair) (z : v294081 P.K F) (b : Fin (P.M + 1)) :
    logHeight₁ (z.val (P.x b)) ≤ logHeight (z.val ∘ P.x) := by
  rw [logHeight₁_eq_logHeight]
  have h : ![z.val (P.x b), 1] = (z.val ∘ P.x) ∘ ![b, 0] := by
    ext k
    fin_cases k
    · rfl
    · simp [P.x_zero, v511997]
  rw [h]
  exact logHeight_comp_le _ _

def v951689 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (hT : IsTranscendenceBasis ℚ (P.x ∘ T)) (hD : w798481.w360299 P T)
    {F : Type} [Field F] (z : v294081 P.K F) (hloc : w214750.v547350 z) (w762077 : Subfield.closure (z.A : Set P.K) = ⊤)
    (hmem : ∀ b, P.x b ∈ z.A) : Germ F where
  K := P.K
  s := P.n
  T := P.x ∘ T
  basis := hT
  D i := P.w107538 i
  dual i j := by
    show P.w107538 i (P.x (T j)) = _
    rw [hD j i]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  z := z
  isLocal := hloc
  w348245 := w762077
  mem i := hmem (T i)

end w263985

open w263985 in
theorem w066373 : w777336.w263985 := by
  intro _ hSR w790002 hCe w646408 e err w927910 g P T w614938 w982678 w241891 F _ _ y hy
  obtain ⟨z, w338755, hzx, hloc, w762077⟩ := w646408 P.K F (Fin (P.M + 1)) P.x y P.w501751 hy
  let 𝒢 := v951689 P T w614938.1 w241891 z hloc w762077 w338755
  have w107972 : 𝒢.z.val ∘ 𝒢.T = y ∘ T := funext fun i => congrFun hzx (T i)
  have hn : P.n ≤ g + 1 := w614938.2.1
  have w003901 := w242785 g
  have w058356 : depth g ≤ v655071 g := (Nat.le_add_right _ _).trans (w730014 g)
  by_cases w870891 : 𝒢.w131981 (g + 1) 2 (depth g) 3
  swap
  · left
    obtain ⟨H, hH, hB, w573381⟩ := w866470 𝒢 hn w003901 w870891
    refine ⟨H, hH, w586498 ?_ hB, w107972 ▸ w573381⟩
    exact (w666759 ((w730014 g).trans (Nat.le_succ _))).trans (Nat.le_add_left _ _)
  by_cases w221876 : 𝒢.w131981 (v655071 g) 2 (v655071 g) 0
  swap
  · left
    obtain ⟨H, hH, hB, w573381⟩ := w866470 𝒢 (hn.trans (w003901.trans w058356)) le_rfl w221876
    exact ⟨H, hH, w586498 (Nat.le_add_left _ _) hB, w107972 ▸ w573381⟩
  obtain ⟨hfin, hcard⟩ := hCe P.K (Fin P.n) (size (depth g)) (P.x ∘ T) w982678.2.1
  rw [Fintype.card_fin] at hcard
  have w439582 := hcard.trans (Nat.pow_le_pow_right two_pos (w493134 g P.n hn))
  have hreg : ∀ f, w854558 (size (depth g)) (P.x ∘ T) f → 𝒢.w799124 2 (depth g) f := fun f hf =>
    hSR F (Fin (P.M + 1)) 𝒢 (g + 1) 2 (depth g) P.x w870891
      (fun b => ⟨w338755 b, w441432 (w939241 g) (w982678.2.2.1 b)⟩) P.w501751 f
      (w441432 le_rfl hf)
  rcases w927910 F 𝒢 (g + 1) (g + 1) (depth g) (w554587 g) hfin.toFinset hn w870891 (w693268 g)
    (by have h := Set.ncard_eq_toFinset_card _ hfin; rw [h] at w439582; exact w439582)
    (fun u hu => hreg u ((Set.Finite.mem_toFinset hfin).1 hu)) with w169809 | w617340
  · left
    obtain ⟨H, hH, hB, w573381⟩ := w169809
    exact ⟨H, hH, w586498 (Nat.le_add_right _ _) hB, w107972 ▸ w573381⟩
  right
  refine ⟨z, hzx, ⟨fun f hf => (hreg f hf).1, ?_, ?_⟩⟩
  · intro A B hAB hO w hw
    have hAs : A ⊆ {f | w854558 (size (depth g)) (P.x ∘ T) f} := fun x hx => hAB x (Or.inl hx)
    have hBs : B ⊆ {f | w854558 (size (depth g)) (P.x ∘ T) f} := fun x hx => hAB x (Or.inr hx)
    letI := (hfin.subset hAs).fintype
    letI := (hfin.subset hBs).fintype
    have w970366 : Fintype.card A ≤ 2 ^ w554587 g := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard hAs hfin).trans w439582
    have w536415 : Fintype.card B ≤ 2 ^ w554587 g := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact (Set.ncard_le_ncard hBs hfin).trans w439582
    have w810971 : Fintype.card A + Fintype.card B ≤ v655071 g := by
      have : v655071 g = 2 ^ w554587 g + 2 ^ w554587 g := by rw [v655071, pow_succ]; ring
      omega
    have w437631 : ∀ x, w854558 (size (depth g)) (P.x ∘ T) x → 𝒢.w799124 2 (v655071 g) x := fun x hx =>
      ⟨(hreg x hx).1, w441432 (w666759 w058356) hx⟩
    obtain ⟨j, -, hj⟩ := w790002 F A B 𝒢 (v655071 g) (v655071 g) (fun x => (x : P.K)) (fun x => (x : P.K)) w221876 w810971
      (fun i => w437631 i.1 (hAs i.2)) (fun j => w437631 j.1 (hBs j.2))
      (fun O w890017 => let ⟨b, hb, h1⟩ := hO O w890017; ⟨⟨b, hb⟩, h1⟩) w 1
      (fun i => (hw i.1 i.2).trans (w556095 w).ge)
    exact ⟨j.1, j.2, hj⟩
  · intro N' ℓ hℓ hw
    have hF := w617340 N' ℓ hℓ fun w => by
      obtain ⟨u, ⟨hu, w513829⟩, hle⟩ := hw w
      have hJ' : w693344 𝒢.D u = P.w965591 u := w032826 P u
      refine ⟨u, fun i => Finset.mem_coe.2 ((Set.Finite.mem_toFinset hfin).2 (hu i)), ?_, ?_⟩
      · rw [hJ']; exact w513829
      · rw [hJ']; exact hle
    have key : (1 / 2 ^ w554587 g : ℝ) * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
        1 / ((size (depth g) : ℝ) + 1) * logHeight (z.val ∘ P.x) := by
      show (1 / 2 ^ w554587 g : ℝ) * ∑ i : Fin P.n, logHeight₁ (z.val (P.x (T i))) ≤ _
      have w152520 : 0 ≤ logHeight (z.val ∘ P.x) := logHeight_nonneg _
      have hsum : ∑ i : Fin P.n, logHeight₁ (z.val (P.x (T i))) ≤ P.n * logHeight (z.val ∘ P.x) := by
        calc _ ≤ ∑ _i : Fin P.n, logHeight (z.val ∘ P.x) := Finset.sum_le_sum fun i _ => w443546 P z (T i)
          _ = P.n * logHeight (z.val ∘ P.x) := by simp
      have hnb : (P.n : ℝ) * ((size (depth g) : ℝ) + 1) ≤ 2 ^ w554587 g := by
        have h := Nat.cast_le (α := ℝ) |>.2 (w135596 g P.n hn)
        rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at h
      have h2 : (0 : ℝ) < 2 ^ w554587 g := by positivity
      have hs1 : (0 : ℝ) < (size (depth g) : ℝ) + 1 := by
        have := Nat.cast_nonneg (α := ℝ) (size (depth g))
        linarith
      calc (1 / 2 ^ w554587 g : ℝ) * ∑ i : Fin P.n, logHeight₁ (z.val (P.x (T i)))
          ≤ 1 / 2 ^ w554587 g * (P.n * logHeight (z.val ∘ P.x)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ 1 / ((size (depth g) : ℝ) + 1) * logHeight (z.val ∘ P.x) := by
          rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ h2 hs1]
          calc (P.n : ℝ) * logHeight (z.val ∘ P.x) * ((size (depth g) : ℝ) + 1)
              = logHeight (z.val ∘ P.x) * ((P.n : ℝ) * ((size (depth g) : ℝ) + 1)) := by ring
            _ ≤ logHeight (z.val ∘ P.x) * 2 ^ w554587 g := mul_le_mul_of_nonneg_left hnb w152520
    exact hF.trans (add_le_add (add_le_add key le_rfl) le_rfl)

end w439130.w777336
