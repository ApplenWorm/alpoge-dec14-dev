import P.M95433
import P.M02305
import P.M98521

namespace w439130.w180618
def w400066 (m : ℕ) : ℕ := (100 * m ^ 3) ^ 12
def w482136 (c n E k : ℕ) : ℕ := (k + 1) * w873140.w885786 c n E ^ 2
def w395421 (a s n k : ℕ) : ℕ :=
  w482136 ((2 * s + 3) * a) n (w873140.w673512 s k) (w564828.w783123 a s n k)
def w338964 (a s n k : ℕ) : ℕ := (w400066 (w395421 a s n k) + 1) * w564828.w783123 a s n k
end w439130.w180618

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179
open w357961 w357961.w560388.w846893 MvPolynomial w873140 w439130.E w439130.E.w735106

variable [v074912] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {e : ℝ}

theorem w496469 (span : w171972) {J₀ Q : ℕ} (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hL : w885911 ι κ φ n s k) (he : 0 ≤ e)
    (w938749 : (2 * s + 8) * e ≤ w864701 k s) (w396452 : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / w864701 k s) ≤ v074912.sz k)
    (hF : ∀ x : v167553 ι φ s k, (w834666 ι κ φ n s k x).v855993 → (∀ l, (w834666 ι κ φ n s k x).τ l ≤ 1) →
      w522312 (w834666 ι κ φ n s k x) (w940986 e) e → w123803 (w834666 ι κ φ n s k x) (w940986 e) e J₀ Q) :
    w157367 ι κ φ n s k (max J₀ ((Q + 1) * v074912.sz k)) ((Q + 1) * v074912.sz k) := by
  intro J pl w g τ γ M hJ' hτ w618899 hM w354958
  have w632629 : (J₀ : ℝ) ≤ J := (Nat.cast_le.2 (le_max_left _ _)).trans hJ'
  have w513829 : (((Q + 1) * v074912.sz k : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 (le_max_right _ _)).trans hJ'
  have hs := hL.le
  have w578897 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := w923383 ι κ φ n s k hι hκ hφ hn hnk hL
  have w786317 : 1 ≤ v074912.sz k := le_trans w578897 hk.le
  have w281186 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) w786317) w513829
  obtain ⟨x, hA, hG, -⟩ := w301847 ι φ s k hι hφ w578897 hs g τ γ (fun j f => v023688 (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((w618899 j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) w281186.le, by
      rw [div_le_iff₀ w281186]; linarith [((w618899 j hj).1 f).2.2.2]⟩, (w618899 j hj).2.2.1, (w618899 j hj).2.2.2⟩)
  have hM' : v023688 M ≤ ((w834666 ι κ φ n s k x).k : ℝ) * J :=
    w354958.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) w281186.le)
  obtain ⟨q, hq, w780477, w423175, w264725⟩ := hF x (hwf x) (w053833 ι κ φ n s k x w578897) (w810299 w578897 he w938749 x) J w632629 M hM hM'
  refine ⟨q, hq, w780477, w423175, ?_⟩
  intro y ex ρ w446436 hρ w294486
  obtain ⟨p, hp, N, w062196, hkp, w844260, w360284, w927163⟩ := w264725 _ _
    (w883166 w136027 ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y ex ρ x w513829 hτ
      (fun j hj => ⟨(w618899 j hj).1, (w618899 j hj).2.1⟩) w780477 w446436 (fun i => (hρ i).1) w294486 hA)
  refine ⟨p, hp, w062196, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => w062196 (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, w157548⟩ := w399896 ι κ φ n s k pl w y ex ρ q p z hp.out hpq (fun i => (hρ i).2) w294486 hz
  obtain ⟨len, w727006, rules⟩ := w927163 _ hrep
  exact w119708 span hι hκ hφ hn hnk hL (fun c => ⟨(hρ c).1.1, w157548 c⟩)
    (fun j _ f => by rw [totalDegree_X]; exact w578897) hkp w844260 w360284 (fun _ _ => Int.ModEq.refl _) he w938749 w396452 w727006
    (dq := fun i f => v023688 (w i f) / J) (fun _ _ => rfl) hG rules hA

end w439130.w949381.w391179

namespace w439130.w180618
open w873140

section
open w357961 w357961.w075803 E E.w816080 E.w969710

theorem w453945 (T : w673368) (w441847 : T.V → ℝ) (s : w560388.w816080) (m : ℕ) (J : ℝ) (hyp : w541061.v724991 T s m)
    (hl : ∀ r ∈ T.rules, 0 ≤ w441847 r.z ∧ w441847 r.z ≤ T.k) (w513829 : w257939 T.n m ≤ J) :
    w285098 T w441847 s m (w400066 m) J := by
  obtain ⟨w097175⟩ := G.w148654
  obtain ⟨A⟩ := w811547 w097175
  obtain ⟨d⟩ := w378748 A
  obtain ⟨-, n0, hQ, w824767⟩ := w787507 hyp
  have w778835 : 10 ^ 6 * (w487940 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ w824767
    have h₁ : w487940 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold w487940; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (w487940 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, w717004, hK, depth⟩ := w724269 T.n (((100 * m ^ 3 : ℕ) : ℝ) ^ 200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [w257939, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) w513829)
  have hT : 10 ^ 6 * ((w487940 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ w717004
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 w778835)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := w652370.w247256 w763812 T.n _ _ _ _ J t (w479996 hT hK (w859533 n0 hT hK depth)) hQ w824767 w717004
  obtain ⟨S, num, w641148, sizes⟩ :=
    w213048 @w323943 d (w785088.w196616 d) T.n J t _ n0 hT hK depth s₁ s₂
  exact w062420 ⟨num, w641148, hQ, n0, w824767, w717004, sizes⟩ hyp hl ((Nat.cast_nonneg _).trans w513829) le_rfl
end

section
open w357961 w357961.w075803 E

theorem w420403 (T : w673368) (w441847 : T.V → ℝ) (c E : ℕ) (wf : T.v855993) (hτ : ∀ l, T.τ l ≤ 1)
    (hc : Fintype.card T.ι ≤ c) (hE : 4 ≤ E) (sp : w522312 T w441847 (1 / E)) :
    w123803 T w441847 (1 / E) (w257939 T.n (w482136 c T.n E T.k)) (w400066 (w482136 c T.n E T.k)) := by
  intro J w513829 M hM w354958
  obtain ⟨s, w975141, w108701, w114542, sF, w727006⟩ := w457980 T.dep T.n c E wf.ne wf.dep hc hE
  have w421781 : 4 ≤ w885786 c T.n E := by
    have pos : 0 < w885786 c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold w482136 at w513829 ⊢
  generalize w885786 c T.n E = F at *
  have w608183 : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have w681963 : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) w608183
  generalize (1 : ℝ) / E = e at *
  have w450000 : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have w677179 : (4 : ℝ) ≤ F := by exact_mod_cast w421781
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have w507001 : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have w387038 : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have w847787 : 0 ≤ J := (Nat.cast_nonneg _).trans w513829
  obtain ⟨q, hq, w780477, w423175, hy⟩ :=
    w453945 (w405816 e T) (fun v => (1 - e) * w441847 v - e) s ((T.k + 1) * F ^ 2) J
    ⟨w995255 wf he w681963 sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km), w975141.trans w387038, w108701, w114542,
      sF.trans (mul_le_mul_of_nonneg_right w387038 s.w161285.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact w010178 he w681963 (sp r hr).1 (sp r hr).2.1)
    w513829 M hM (w354958.trans (mul_le_mul_of_nonneg_right (by linarith) w847787))
  refine ⟨q, hq, w780477, w423175, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, w729626, ex, un, w499361, w764768, rules⟩ := hy y a (w407216 hV)
  have σ1 : 1 ≤ σ := by linarith
  have w314287 := s.w161285
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ w499361) w314287.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) w114542
  refine ⟨p, hp, (1 - e) * (s.N * σ), w729626, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans w499361).trans ((le_self_pow₀ σ1 (by norm_num)).trans w764768)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans w764768
  · have law := w727006 p W ζ σ X y' T.k wf.card.2.2 ex un w499361 w764768
    refine ⟨_, law, w106077 he w681963 (by linarith) ?_ law.nonneg (rules y' hy')⟩
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) w450000, ← mul_assoc, mul_comm (F : ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
end

open w949381 w949381.w391179 in
theorem w377850 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ) (hι : Fintype.card ι ≤ a)
    (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a) (hak : a ≤ k) (hn : 0 < n) (hnk : n ≤ k)
    (hs : s ≤ k) : E.w157367 ι κ φ n s k (max (w257939 n (w395421 a s n k)) (w338964 a s n k))
      (w338964 a s n k) := by
  letI := w564828.w427031 a s n
  have hk : 1 ≤ k := hn.trans_le hnk
  have w865349 : w885911 ι κ φ n s k :=
    w564828.w398101 hι hκ hφ ha hak hn hnk hs (E := (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2)) rfl
      le_rfl (min_le_left (w846084.w892680 (Fintype.card ι) n (w285131 k s)) (w424983 (Fintype.card ι) n (w285131 k s)))
  have four : 4 ≤ w673512 s k := le_trans (by omega) (Nat.le_self_pow (by omega) (2 * k + 2))
  refine w496469 (w564828.w573782 a s n w846084.w550384) (hι.trans hak)
    (hκ.trans hak) (hφ.trans hak) hn hnk w865349
    (by positivity) (w250139 hk hs) (w266498 hk a s n)
    fun x wf hτ sp => w420403 _ _ ((2 * s + 3) * a) (w673512 s k) wf hτ ?_ four sp
  show Fintype.card (w534253 ι κ φ s) ≤ _
  exact w564828.w470253 hι hκ hφ ha

end w439130.w180618
