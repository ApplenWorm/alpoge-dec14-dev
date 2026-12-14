module

public import P.M83999

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace w668215
variable {P : Type} (G : w615083 P) (z : P)

abbrev Germ : Type := {p : ℕ → P // ∃ b, ∀ n : ℕ, n * G.d z (p n) ≤ b}

noncomputable def w917286 (r : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one r

theorem w052959 (r : ℝ) : w917286 r ∈ Set.Icc (0 : ℝ) 1 := (Set.projIcc (0 : ℝ) 1 zero_le_one r).2

theorem w517151 {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : w917286 r = r := by
  rw [w917286, Set.projIcc_of_mem _ hr]

theorem w612545 (r : ℝ) : w917286 r ≤ |r| := by
  rw [w917286, Set.coe_projIcc]
  exact max_le (abs_nonneg r) ((min_le_right ..).trans (le_abs_self r))

theorem w709454 (p q : Germ G z) (r : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.w281695 (p.1 n) (q.1 n) (w917286 r)) ≤ b := by
  obtain ⟨b, hb⟩ := p.2
  obtain ⟨b', hb'⟩ := q.2
  have hr := w052959 r
  refine ⟨(1 - w917286 r) * b + w917286 r * b', fun n => ?_⟩
  have h := w196699 _ hr (w087353 G (p.1 n) (q.1 n) hr) (w631648 G _ _ hr) z
  rw [G.v866139 _ z, G.v866139 _ z, G.v866139 _ z] at h
  have h1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
  have h2 := mul_le_mul_of_nonneg_left (hb n) (sub_nonneg.2 hr.2)
  have h3 := mul_le_mul_of_nonneg_left (hb' n) hr.1
  linarith

noncomputable def w508194 (p q : Germ G z) (r : ℝ) : Germ G z :=
  ⟨fun n => G.w281695 (p.1 n) (q.1 n) (w917286 r), w709454 G z p q r⟩

theorem w549473 (p : P) (t : ℝ) : ∃ b, ∀ n : ℕ, n * G.d z (G.w281695 z p (w917286 (t / n))) ≤ b := by
  refine ⟨|t| * G.d z p, fun n => ?_⟩
  rw [w087353 G z p (w052959 _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (G.w147118 ..)
  refine (mul_le_mul_of_nonneg_left (w612545 _) (Nat.cast_nonneg n)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [abs_div, Nat.abs_cast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne')]

noncomputable def w617739 (p : P) (t : ℝ) : Germ G z := ⟨fun n => G.w281695 z p (w917286 (t / n)), w549473 G z p t⟩

def w767405 (n : ℕ) : v412880 (Germ G z) := (G.v663963 fun p : Germ G z => p.1 n).v563462 n (Nat.cast_nonneg n)

theorem w470299 (n : ℕ) (p q : Germ G z) : (w767405 G z n).d p q = n * G.d (p.1 n) (q.1 n) := by
  rw [w767405, v412880.w622924, v412880.w153851]

theorem w979913 {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in hyperfilter ℕ, (n : ℝ) ≠ 0 ∧ t / n ∈ Set.Icc (0 : ℝ) 1 := by
  refine Nat.hyperfilter_le_atTop ?_
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ).eventually_gt_atTop t] with n hn
  have h0 : (0 : ℝ) < n := ht.trans_lt hn
  exact ⟨h0.ne', div_nonneg ht h0.le, (div_le_one h0).2 hn.le⟩

def w848504 {Q : Type} (G₁ : v412880 Q) (w617739 : P → ℝ → Q) : Prop :=
  ∀ p p' s t, 0 ≤ s → 0 ≤ t → Tendsto (fun n : ℕ => n * G.d (G.w281695 z p (s / n)) (G.w281695 z p' (t / n)))
    (hyperfilter ℕ) (𝓝 (G₁.d (w617739 p s) (w617739 p' t)))

theorem w686946 : ∃ (Q : Type) (G₁ : w615083 Q) (w617739 : P → ℝ → Q), (∀ O, G.v974137 O → G₁.v974137 O) ∧
    (∀ x : w048932 P, G₁.val { x with y := fun v => w617739 (x.y v) 1 } ≤ G.val x) ∧ w848504 G z G₁.tov412880 w617739 := by
  obtain ⟨F, hF, w245098⟩ := v412880.w326539 (hyperfilter ℕ) (w767405 G z) fun p q => by
    obtain ⟨b, hb⟩ := p.2
    obtain ⟨b', hb'⟩ := q.2
    refine ⟨b + b', Eventually.of_forall fun n => ?_⟩
    have t := mul_le_mul_of_nonneg_left (G.w707229 (p.1 n) z (q.1 n)) (Nat.cast_nonneg (α := ℝ) n)
    rw [G.v866139 (p.1 n) z] at t
    rw [w470299]
    linarith [hb n, hb' n]
  have hd := v412880.w229311 hF
  have w702938 : ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1, F.d p (w508194 G z p q r) = r * F.d p q ∧
      F.d (w508194 G z p q r) q = (1 - r) * F.d p q := fun p q r hr => by
    refine ⟨tendsto_nhds_unique (hd _ _) (((hd p q).const_mul r).congr fun n => ?_),
      tendsto_nhds_unique (hd _ _) (((hd p q).const_mul (1 - r)).congr fun n => ?_)⟩
    · simp only [w470299, w508194, w517151 hr, w087353 G _ _ hr]; ring
    · simp only [w470299, w508194, w517151 hr, w631648 G _ _ hr]; ring
  refine ⟨Germ G z, ⟨F, w508194 G z, w702938⟩, w617739 G z, fun O hO => ?_, fun x => ?_, fun p p' s t hs ht => ?_⟩
  · exact w245098 O (Eventually.of_forall fun n => v412880.v974137.v563462 (v412880.v974137.v663963 hO _) _ _)
  · refine le_of_tendsto (hF _) ?_
    filter_upwards [w979913 zero_le_one] with n ⟨hn, hr⟩
    have h := G.v964276 x.T (fun _ => z) x.y (fun v => G.w281695 z (x.y v) (1 / n)) hr fun v => G.w765257 _ _ _ hr
    rw [G.w995867 x.T (fun _ => z) fun _ _ => rfl, mul_zero, zero_add] at h
    have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)
    rw [← mul_assoc, mul_one_div_cancel hn, one_mul] at h'
    refine le_of_eq_of_le ?_ h'
    show n * G.val (w156992 x.T fun v => G.w281695 z (x.y v) (w917286 (1 / n))) = _
    rw [w517151 hr]
  · refine (hd (w617739 G z p s) (w617739 G z p' t)).congr' ?_
    filter_upwards [w979913 hs, w979913 ht] with n hs' ht'
    simp only [w470299, w617739, w517151 hs'.2, w517151 ht'.2]

namespace w848504
variable {G z} {Q : Type} {G₁ : v412880 Q} {w617739 : P → ℝ → Q} (h : w848504 G z G₁ w617739)
include h

theorem w014641 (p : P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : G₁.d (w617739 p s) (w617739 p t) = |s - t| * G.d z p := by
  refine tendsto_nhds_unique (h p p s t hs ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [w979913 hs, w979913 ht] with n hs' ht'
  rw [w517370 G z p hs'.2 ht'.2, ← sub_div, abs_div, Nat.abs_cast]
  field_simp [hs'.1]

theorem w171398 (p p' : P) {t : ℝ} (ht : 0 ≤ t) : G₁.d (w617739 p 0) (w617739 p' t) = t * G.d z p' := by
  refine tendsto_nhds_unique (h p p' 0 t le_rfl ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [w979913 ht] with n ht'
  rw [zero_div, w583735 _ (w132621 G z p), w087353 G z p' ht'.2]
  field_simp [ht'.1]

theorem w259407 (p p' : P) : G₁.d (w617739 p 1) (w617739 p' 1) ≤ G.d p p' := by
  refine le_of_tendsto (h p p' 1 1 zero_le_one zero_le_one) ?_
  filter_upwards [w979913 zero_le_one] with n ⟨hn, hr⟩
  refine (mul_le_mul_of_nonneg_left (w253327 G z p p' hr) (Nat.cast_nonneg n)).trans_eq ?_
  field_simp

theorem w227008 {a b : P} (hab : G.d a b = G.d z a + G.d z b) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    G₁.d (w617739 a s) (w617739 b t) = s * G.d z a + t * G.d z b := by
  refine tendsto_nhds_unique (h a b s t hs ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [w979913 hs, w979913 ht] with n hs' ht'
  have t1 := G.w707229 (G.w281695 z a (s / n)) z (G.w281695 z b (t / n))
  have t2 := G.w707229 a (G.w281695 z a (s / n)) b
  have w823203 := G.w707229 (G.w281695 z a (s / n)) (G.w281695 z b (t / n)) b
  rw [G.v866139 _ z, w087353 G z a hs'.2, w087353 G z b ht'.2] at t1
  rw [G.v866139 a (G.w281695 ..), w631648 G z a hs'.2] at t2
  rw [w631648 G z b ht'.2] at w823203
  have he : G.d (G.w281695 z a (s / n)) (G.w281695 z b (t / n)) = s / n * G.d z a + t / n * G.d z b := by linarith
  rw [he]
  field_simp [hs'.1]

theorem w328603 (p q : P) {s t e : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : Tendsto (fun n : ℕ => n * (G.d q (G.w281695 z p (t / n)) - G.d z q)) (hyperfilter ℕ) (𝓝 e)) :
    G₁.d (w617739 q s) (w617739 p t) ^ 2 ≤ (t * G.d z p) ^ 2 + 2 * (s * G.d z q) * e + (s * G.d z q) ^ 2 := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have hlim := ((((hinv.const_mul s).const_sub 1).mul_const ((t * G.d z p) ^ 2)).add
    ((((he.pow 2).mul hinv).add (he.const_mul (2 * G.d z q))).const_mul s)).add_const ((s * G.d z q) ^ 2)
  refine (le_of_tendsto_of_tendsto ((h q p s t hs ht).pow 2) hlim ?_).trans_eq (by ring)
  filter_upwards [w979913 hs, w979913 ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
  have w621878 := mul_le_mul_of_nonneg_left (w339728 G z q hs' (G.w281695 z p (t / n))) (sq_nonneg (n : ℝ))
  rw [w087353 G z p ht'] at w621878
  rw [mul_pow]
  refine w621878.trans_eq ?_
  field_simp
  ring

end w848504

end w668215

end w357961
