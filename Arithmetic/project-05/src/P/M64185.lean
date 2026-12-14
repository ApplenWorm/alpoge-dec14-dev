module
public import P.M12993

@[expose] public section

noncomputable section
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.Core
namespace w439130.w966260.w738162

def w708630 (s g ρ w523663 : ℕ) : ℕ := Nat.log 2 (100 * w523663 * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s) + 1

theorem w055288 (s g ρ w523663 : ℕ) :
    100 * w523663 * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ w708630 s g ρ w523663 :=
  Nat.lt_pow_succ_log_self (by norm_num) _

theorem w005168 {γ Φ B : Type} {s A l c W D₀ g ρ m : ℕ} (𝓜 : v827334 γ s Φ B) (𝒜 : w891346 γ Φ B s A)
    (hA : w950545 𝓜 l c W D₀ 𝒜) (κ : γ → ℤ) (hκ : 𝓜.w165908 κ) (p : ℕ) [Fact p.Prime] {𝒜' : Type}
    [CommRing 𝒜'] (M : w875186 ℤ 𝒜' s g ρ Φ B) (hfr : ∀ β i, M.fr β i = 𝓜.fr β i) (w432456 : M.root = 𝓜.root)
    (w402477 : ∀ β, M.v054334 β = M.gen (𝓜.w353116 β))
    (hχ : ∀ (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p (m + 1) S)
      (Θ : TruncatedWittVector p (m + 1) S), IsUnit (w294026 κ T 𝓜.dl) → w634623 κ T Θ 𝓜.W = 0 →
      ∃ χ : 𝒜' →+* TruncatedWittVector p (m + 1) S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
        ∀ f, w294026 κ T 𝓜.dl * χ (M.gen f) = w634623 κ T Θ (𝓜.el f))
    (Q : v129527 (w080701.w702044 p) fun _ : Fin s => m + 1) (f : w241067 B s A) (κ' : ℕ)
    (hloc : M.w615009 p (w080701.w702044 p) (Int.castRingHom _) l m (D₀ * p ^ m) κ' Q f.1 f.w891010 f.v874003
      (f.w168884 l c W * p ^ m)) :
    ∃ R : v129527 (w080701.w702044 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => m + 1,
      R ∈ w271546 p _ _ 1 ((1 * ((D₀ * p ^ m : ℕ) : ℝ) + κ') / (p : ℝ) ^ m) ∧
      R ∈ w271546 p _ _ (Sum.elim 0 1) ((0 * ((D₀ * p ^ m : ℕ) : ℝ) + κ') / (p : ℝ) ^ m) ∧
      𝒜.w042895 κ p (m + 1) f Q R := by
  obtain ⟨w287700, w542852, w565847, w428503⟩ := hloc
  refine ⟨w502286 (D₀ * p ^ m) w287700, w517801 p _ _ w287700 w542852 w565847 1 1 le_rfl (fun _ => rfl)
    (fun _ => ⟨zero_le_one, le_rfl⟩), w517801 p _ _ w287700 w542852 w565847 (Sum.elim 0 1) 0 zero_le_one
    (fun _ => rfl) (fun _ => ⟨zero_le_one, le_rfl⟩), ?_⟩
  intro S _ _ x Θ Y Z β hD hW hY w512847 hβ
  have hD0 : IsUnit (w294026 κ (fun v => (x v).coeff 0) 𝒜.D) := by rwa [← w450928]
  obtain ⟨hu0, w029106⟩ := hA.2.2.2.2 κ S (fun v => (x v).coeff 0) (Θ.coeff 0)
  obtain ⟨w487927, hx0⟩ := hu0.1 hD0
  obtain ⟨w774279, w932084, w662666, w291834, w046733, w176746⟩ := w029106 f
  have w547309 : w634623 κ (fun i => (x (.inl i)).coeff 0) (Θ.coeff 0) 𝓜.W = 0 := by
    have h := hW 0 (Nat.succ_pos m)
    rw [w386065, hA.2.1, w423530, WittVector.zero_coeff] at h
    exact h
  have w378312 : IsUnit (w294026 κ (fun v => WittVector.truncate (m + 1) (x v)) 𝒜.D) := by
    rw [← w019039]
    exact w938948 (K := w080701.w702044 p) m hD
  obtain ⟨hut, hft⟩ := hA.2.2.2.2 κ (TruncatedWittVector p (m + 1) S) (fun v => WittVector.truncate (m + 1) (x v))
    (WittVector.truncate (m + 1) Θ)
  obtain ⟨w225579, -⟩ := hut.1 w378312
  obtain ⟨-, -, -, -, w314734, w532844⟩ := hft f
  have w448513 : w634623 κ (fun i => WittVector.truncate (m + 1) (x (.inl i))) (WittVector.truncate (m + 1) Θ) 𝓜.W = 0 := by
    have h := w494380 hW
    rw [w747662, map_zero, hA.2.1, w423530] at h
    exact h
  obtain ⟨χ, w712017, w325335⟩ := hχ S (fun i => WittVector.truncate (m + 1) (x (.inl i))) (WittVector.truncate (m + 1) Θ)
    w225579 w448513
  have hG : ∀ a, w294026 κ (fun i => (x (.inl i)).coeff 0) 𝓜.dl * (χ (M.gen a)).coeff 0 =
      w634623 κ (fun i => (x (.inl i)).coeff 0) (Θ.coeff 0) (𝓜.el a) := by
    intro a
    have h := congrArg (fun y => TruncatedWittVector.coeff 0 y) (w325335 a)
    simp only [w816223] at h
    rw [← w019039 (WittVector.truncate (m + 1)) κ (fun i => x (.inl i)) 𝓜.dl,
      ← w747662 (WittVector.truncate (m + 1)) κ (fun i => x (.inl i)) Θ (𝓜.el a), w899065,
      w899065, w450928, w386065] at h
    exact h
  obtain ⟨-, hinv, -⟩ := hκ S (fun i => (x (.inl i)).coeff 0) (Θ.coeff 0) (fun a => (χ (M.gen a)).coeff 0) w487927 w547309 hG
  have w597482 : ∀ i, w294026 κ (fun v => (x v).coeff 0) 𝒜.D * Y i =
      w634623 κ (fun v => (x v).coeff 0) (Θ.coeff 0) (𝒜.y f i) := by
    intro i
    have h := hY i
    rwa [w450928, w386065] at h
  have w019127 : ∀ i, w294026 κ (fun v => (x v).coeff 0) 𝒜.D * (Z i).coeff 0 =
      w634623 κ (fun v => (x v).coeff 0) (w634623 κ (fun v => (x v).coeff 0) (Θ.coeff 0) (𝒜.w456816 f i)) (𝒜.w476996 f i) := by
    intro i
    have h := w512847 i 0 (Nat.succ_pos m)
    rwa [WittVector.mul_coeff_zero, w450928, w386065, w386065] at h
  have w104329 : (Z none).coeff 0 = (x (.inr (f, false))).coeff 0 := by
    have h := w019127 none
    rw [(hA.2.2.1 f).2, w750064] at h
    exact w863932 hD0 h w046733
  have w502759 : Y (.inr (.inl ())) = (x (.inr (f, true))).coeff 0 := w863932 hD0 (w597482 _) w932084
  have w817816 : ∀ a, Y (.inl a) = (x (.inr (f, true))).coeff 0 * (χ (M.gen a)).coeff 0 :=
    fun a => w617375 hD0 w487927 (w597482 _) (w774279 a) (hG a)
  have w814361 : (x (.inr (f, true))).coeff 0 ^ D₀ * (x (.inr (f, false))).coeff 0 ^ f.w168884 l c W * β =
      (χ (M.gen (𝓜.w353116 f.1))).coeff 0 ^ l := by
    have h := hβ
    rw [w450928, w386065] at h
    exact w217819 hD0 w487927 h w291834 (hG _)
  have ht : ∀ i, Y (.inr (.inr i)) * (Z (some i)).coeff 0 = (Z none).coeff 0 ^ f.v874003 := by
    intro i
    have hz := w019127 (some i)
    rw [(hA.2.2.2.1 f i).2, w423530] at hz
    rw [w104329]
    exact w618154 (by omega) hD0 w487927 (hx0 _) (w597482 _) (w662666 i) hz (w176746 i _) (hG _) (hG _)
      (hinv _).1
  have w272961 : WittVector.truncate (m + 1) (Z none) = WittVector.truncate (m + 1) (x (.inr (f, false))) := by
    have h := w494380 (w512847 none)
    rw [(hA.2.2.1 f).2, w750064, map_mul, w019039, w747662, map_zero] at h
    exact w863932 w378312 h w314734
  have hd : ∀ i, χ (M.gen (M.fr f.1 i)) * WittVector.truncate (m + 1) (Z none) ^ (-f.w891010 i).toNat =
      WittVector.truncate (m + 1) (Z none ^ (f.w891010 i).toNat * Z (some i)) := by
    intro i
    have h := w494380 (w512847 (some i))
    rw [(hA.2.2.2.1 f i).2, map_mul, w019039, w747662, w747662, w423530] at h
    rw [hfr, map_mul, map_pow, w272961]
    exact w928081 w378312 w225579 h (w532844 i _) (w325335 _)
  have hσ : ∀ c, χ (algebraMap ℤ 𝒜' c) = WittVector.truncate (m + 1)
      (WittVector.map (algebraMap (w080701.w702044 p) S) ((Int.castRingHom (WittVector p (w080701.w702044 p))) c)) :=
    fun c => by simp
  have w137697 := w428503 S χ (Z none) (fun i => Z (some i)) (fun i => Y (.inr (.inr i))) hσ (w104329 ▸ hx0 _) ht hd
  have hQx : ev (w080701.w702044 p) _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
      ev (w080701.w702044 p) _ (fun l => x (.inl l)) Q :=
    w221768 (fun i j hj => by rw [w432456, hfr, w712017, w936064 _ hj]) Q
  rw [hQx, w402477, w104329] at w137697
  have w048178 : (WittVector.teichmuller p (Y (.inr (.inl ())))).coeff 0 = (x (.inr (f, true))).coeff 0 := by
    rw [WittVector.teichmuller_coeff_zero, w502759]
  have hR : ev (w080701.w702044 p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) (w502286 (D₀ * p ^ m) w287700) =
      (x (.inr (f, true))).coeff 0 ^ (D₀ * p ^ m) * aeval (Sum.elim (fun a => (χ (M.gen a)).coeff 0)
        (w617962 p (Z none) (fun i => Z (some i)) fun i => Y (.inr (.inr i)))) w287700 := by
    simp only [ev]
    rw [w823062 (D₀ * p ^ m) w287700 w542852 _ (fun a => (χ (M.gen a)).coeff 0)
      (w617962 p (Z none) (fun i => Z (some i)) fun i => Y (.inr (.inr i)))]
    · exact congrArg (· * _) (congrArg (· ^ (D₀ * p ^ m)) w048178)
    · rintro (a | ⟨o, j⟩ | i)
      · show (WittVector.teichmuller p (Y (.inl a))).coeff 0 =
          (WittVector.teichmuller p (Y (.inr (.inl ())))).coeff 0 * (χ (M.gen a)).coeff 0
        rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, w502759, w817816]
      · cases o <;> rfl
      · show (WittVector.teichmuller p (Y (.inr (.inr i)))).coeff 0 = Y (.inr (.inr i))
        rw [WittVector.teichmuller_coeff_zero]
  rw [hR, Nat.add_sub_cancel]
  exact w114034 (hx0 _) w137697 w814361

end w439130.w966260.w738162

theorem w439130.w966260.w738162.w552472 : w439130.w966260.w738162.w807530 := by
  intro hU w908336 γ Φ B _ _ _ s 𝓜 hs
  obtain ⟨g, -, hUg⟩ := hU γ Φ B s 𝓜
  set c' := w708630 s g 𝓜.W.natDegree (Fintype.card B)
  have hc' : 1 ≤ c' := by
    show 1 ≤ w708630 s g 𝓜.W.natDegree (Fintype.card B)
    unfold w708630
    omega
  refine ⟨4 * c', 27 * g * s ^ 2 * (4 * c'), by omega, fun l A 𝒜 hA κ hκ p _ hp w626069 => ?_⟩
  obtain ⟨𝒜', _, M, hfr, w432456, w402477, hχ⟩ := hUg κ hκ
  have : DecidableEq B := Classical.decEq B
  obtain ⟨Q, w307765, w382668, w669947⟩ := w908336 p ℤ 𝒜' Φ B s g 𝓜.W.natDegree l c' M (Int.castRingHom _) hs hp
    (w055288 _ _ _ _)
  have w527694 : (0 : ℝ) < (p : ℝ) ^ 2 ^ l := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have key : ∀ f : w241067 B s A, ∃ R : v129527 (w080701.w702044 p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1,
      R ∈ w271546 p _ _ 1 (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      R ∈ w271546 p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      𝒜.w042895 κ p (2 ^ l + 1) f Q R := by
    intro f
    have hlocal : M.w615009 p (w080701.w702044 p) (Int.castRingHom _) l (2 ^ l)
        (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q f.1 f.w891010
        f.v874003 (f.w168884 l (4 * c') (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) := by
      by_cases hk : f.2.1 = 0
      · have w686919 : f.v874003 = 0 := by simp [w241067.v874003, hk]
        by_cases he : f.w891010 = 0
        · have hN : f.w168884 l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') = 0 := by
            simp [w241067.w168884, hk,      he]
          rw [w686919, hN, zero_mul, he]
          exact (w669947 f.1).1
        · have hN : f.w168884 l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') =
              min (l + 4 * c' + ∑ i,        (f.w891010 i).natAbs) (2 ^ l * s * (l + 4 * c') + 4 * c') := by
            simp [w241067.w168884, hk,      he]
          rw [w686919, hN]
          refine (w669947 f.1).2.1 f.w891010 ?_
          obtain ⟨i, hi⟩ := Function.ne_iff.1 he
          refine ⟨i, fun hdvd => hi (Int.eq_zero_of_abs_lt_dvd hdvd ?_)⟩
          have hb := (f.2.2 i).2
          have hA' : (A : ℤ) < p := by      exact_mod_cast w626069
          rw [abs_lt]
          simp only [w241067.w891010]
          constructor <;> linarith [hb.1,   hb.2]
      · have w686919 : f.v874003 = 1 := by simp [w241067.v874003, hk]
        have hN : f.w168884 l (4 * c') (2   ^ l * s * (l + 4 * c') + 4 * c') = 2 ^ l * s * (l + 4 * c') + 4 * c' := by
          simp [w241067.w168884, hk]
        rw [w686919, hN]
        exact (w669947 f.1).2.2 f.w891010
    obtain ⟨R, h1, h2, h3⟩ := w005168 𝓜 𝒜 hA κ hκ p M hfr w432456 w402477 (hχ p (2 ^ l + 1)) Q f _ hlocal
    refine ⟨R, ?_, ?_, h3⟩
    · convert h1 using 2
      rw [eq_div_iff w527694.ne']
      push_cast
      ring
    · convert h2 using 2
      rw [eq_div_iff w527694.ne']
      push_cast
      ring
  choose R hR using key
  refine ⟨Q, R, w307765, ?_, hR⟩
  refine w606670.2 fun e he => (w606670.1 w382668 e he).trans (Nat.cast_le.2 ?_)
  have h1 : s * (l + 4 * c' + 1) ≤ 2 * (s * (l + 4 * c')) := by nlinarith
  have h2 : s * (l + 4 * c') ≤ 2 ^ l * s * (l + 4 * c') := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  linarith
