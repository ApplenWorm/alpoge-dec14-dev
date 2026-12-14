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
namespace w439130.w180618
open w873140

section
open w357961 w357961.w075803 E E.w969710

theorem w453945 (T : w673368) (w441847 : T.V → ℝ) (s : w560388.w816080) (m : ℕ) (J : ℝ) (hyp : w541061.v724991 T s m)
    (hl : ∀ r ∈ T.rules, 0 ≤ w441847 r.z ∧ w441847 r.z ≤ T.k) (w513829 : w257939 T.n m ≤ J) :
    w285098 T w441847 s m (w400066 m) J :=
  w292493 w724269 (w213048 @w323943) hyp hl w513829 le_rfl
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

end w439130.w180618
