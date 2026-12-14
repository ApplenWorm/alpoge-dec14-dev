module
public import P.M41266

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open w439130 w439130.w966260.Core w439130.w966260.v534810 MvPolynomial NumberField

namespace w468526

theorem w058253 {x : ℤ} {X b : ℕ} (hX : 1 ≤ X) (h : x.natAbs ≤ X ^ b) : v023688 x ≤ b * Real.log X := by
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (Nat.one_le_cast.2 hX)) ?_)
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast h

theorem w564508 (hT : w158574) {γ Φ B : Type} {s : ℕ} {𝓖 : v827334 γ s Φ B} {c : γ → ℤ}
    {𝓜 : v827334 Empty s Φ B} (hs : w440010 𝓖 c 𝓜) {X b κ m J₀ Q N : ℕ} (hc : ∀ g, (c g).natAbs ≤ X ^ b) (hX : 2 ≤ X)
    (hV : w382122 𝓖 b κ m J₀ Q) (hN : 2 * (J₀ + Q * b ^ 2) ≤ N) {J : ℝ} (w513829 : N * Real.log X ≤ J) {t : Fin s → ℚ}
    {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {ϑ : L} {w : Nat.Primes → w682678 L} {β : Nat.Primes → B}
    {τ : L →+* ℂ} {βi : B} (hat : w191277 𝓜 b t L ϑ) (ht : ∀ i, Height.logHeight₁ (t i) ≤ b * J)
    (hw : ∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i, w581013 (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i))))
    (hsum : J / b ≤ (∑ᶠ q : Nat.Primes, (w628036 (w q) q (𝓜.val Empty.elim t ϑ (𝓜.w353116 (β q))) -
        𝓜.v874003 Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) - Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.w353116 βi))‖) :
    v667774 κ m J t := by
  obtain ⟨hH, hP, w107972⟩ := hT 𝓖 c 𝓜 hs
  obtain ⟨-, hfr, -, -, -, -, -, hph⟩ := hs.tree
  have w079641 : 1 / 2 ≤ Real.log X :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (by exact_mod_cast hX))
  have w702372 : 0 ≤ Real.log X := by linarith
  have hN' : (2 * (J₀ + Q * b ^ 2) : ℝ) * Real.log X ≤ J :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) w702372).trans w513829
  have a1 : (J₀ : ℝ) * (1 / 2) ≤ J₀ * Real.log X := mul_le_mul_of_nonneg_left w079641 (Nat.cast_nonneg _)
  have a2 : (Q * b ^ 2 : ℝ) * (1 / 2) ≤ Q * b ^ 2 * Real.log X := mul_le_mul_of_nonneg_left w079641 (by positivity)
  have a3 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have w560602 : (0 : ℝ) ≤ Q * b ^ 2 := by positivity
  have w828684 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have w128421 : (b : ℝ) ≤ b ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero b
  have root : w634623 c (fun i => (t i : L)) ϑ 𝓖.W = 0 := by
    have := hat.root
    rwa [w634623, Polynomial.eval₂_eq_eval_map, ← (hP L _).2.1, ← Polynomial.eval₂_eq_eval_map] at this
  refine hV J c t b.factorial (by linarith) (fun g => ?_) (hH hat.w765667) ht ((hP ℚ t).1 ▸ hat.ne)
    (fun f => (hP ℚ t).2.2 f ▸ hat.sep f) (Int.natCast_ne_zero.2 b.factorial_ne_zero) ?_ L ϑ w β τ βi hat.card
    ((hP L _).2.1 ▸ hat.split.1) (fun f => (hP L _).2.2 f ▸ hat.split.2 f) root (fun q => ⟨(hw q).1, fun h i => ?_⟩) ?_
  · have := mul_le_mul_of_nonneg_left ((w058253 (by omega) (hc g)).trans (mul_le_mul_of_nonneg_right w128421 w702372)) w828684
    linarith
  · have h₁ : v023688 (b.factorial : ℤ) ≤ b * Real.log (b + 1 : ℕ) :=
      w058253 (Nat.succ_pos b) (b.factorial_le_pow.trans (Nat.pow_le_pow_left b.le_succ b))
    have h₂ : Real.log (b + 1 : ℕ) ≤ b := by
      simpa using Real.log_le_sub_one_of_pos (x := (b + 1 : ℕ)) (by positivity)
    have := mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg b))) w828684
    linarith
  · rw [w107972, hfr]
    exact (hw q).2 (not_le.1 fun hq => h (Int.natCast_dvd_natCast.2 (q.2.dvd_factorial.2 hq))) i
  · simpa only [v827334.v874003, w107972, hfr, hph] using hsum

theorem v983619 {I : Type} [Finite I] (f : I → ℕ) : ∃ N, ∀ i, f i ≤ N :=
  (Set.finite_range f).bddAbove.imp fun _ h i => h ⟨i, rfl⟩

end w468526
open w468526

theorem w892420 : w256349 := by
  intro hT hG hV d
  choose 𝒢 fin _ cover using fun (b s : ℕ) (S : Finset (Frame d s)) => hG (w747716 d s S) S s b
  have : ∀ b s S, Finite (𝒢 b s S) := fun b s S => (fin b s S).to_subtype
  choose κ J₀ Q hQ using fun (b : ℕ) (i : Σ (s : Fin d) (S : Finset (Frame d (s + 1))), 𝒢 (b + 1) (s + 1) S) =>
    hV _ _ _ _ i.2.2.1 (b + 1) (Nat.succ_pos _) b.succ_pos
  choose w927159 w528198 using fun b => v983619 (κ b)
  choose w668957 w285666 using fun b m => v983619 fun i => 2 * (J₀ b i m + Q b i m * (b + 1) ^ 2)
  refine ⟨fun b => w927159 (b - 1), fun b => w668957 (b - 1), fun G w009056 s S 𝓜 X b m J t L _ _ _ ϑ w β τ βi hs w361782 hdb hX w387345 w513829 hat
    ht hw hsum => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨𝓖, w890175, c, w217862, hc⟩ := cover _ _ S X 𝓜 w387345
  obtain ⟨H, H0, w357067, w891873⟩ := w564508 hT w217862 hc hX (hQ b ⟨⟨s, w361782⟩, S, 𝓖, w890175⟩ m)
    (w285666 b m ⟨⟨s, w361782⟩, S, 𝓖, w890175⟩) w513829 hat ht hw hsum
  exact ⟨H, H0, ⟨w357067.1.trans ((w528198 b _).trans (w009056 (b + 1))), w357067.2⟩, w891873⟩

end w439130.w966260.w930355
