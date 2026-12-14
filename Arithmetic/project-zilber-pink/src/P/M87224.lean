module

public import P.M83999

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace w668215
variable {P : Type} (G : w615083 P) (z : P)

abbrev Germ : Type := {p : ℕ → P // ∃ b, ∀ n : ℕ, n * G.d z (p n) ≤ b}

noncomputable def w917286 (r : ℝ) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one r

theorem w052959 (r : ℝ) : w917286 r ∈ Set.Icc (0 : ℝ) 1 :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one r).2

theorem w517151 {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : w917286 r = r :=
  congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hr)

theorem w709454 (p q : Germ G z) (r : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.w281695 (p.1 n) (q.1 n) (w917286 r)) ≤ b := by
  obtain ⟨b, hb⟩ := p.2
  obtain ⟨b', hb'⟩ := q.2
  have hc := w052959 r
  refine ⟨b + b', fun n => ?_⟩
  have h := w196699 G.tov412880 hc (G.w765257 (p.1 n) (q.1 n) _ hc).1
    (G.w765257 _ _ _ hc).2 z
  rw [G.v866139 (p.1 n), G.v866139 (q.1 n), G.v866139] at h
  have h0 := hb 0
  have w918091 := hb' 0
  simp only [Nat.cast_zero, zero_mul] at h0 w918091
  nlinarith [mul_le_mul_of_nonneg_left h n.cast_nonneg, hb n, hb' n, hc.1, hc.2,
    mul_nonneg (sub_nonneg.2 hc.2) (sub_nonneg.2 (hb n)), mul_nonneg hc.1 (sub_nonneg.2 (hb' n))]

noncomputable def w508194 (p q : Germ G z) (r : ℝ) : Germ G z :=
  ⟨fun n => G.w281695 (p.1 n) (q.1 n) (w917286 r), w709454 G z p q r⟩

theorem w549473 (p : P) (t : ℝ) :
    ∃ b, ∀ n : ℕ, n * G.d z (G.w281695 z p (w917286 (t / n))) ≤ b := by
  refine ⟨|t| * G.d z p, fun n => ?_⟩
  rw [w087353 G _ _ (w052959 _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (G.w147118 _ _)
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc (n : ℝ) * w917286 (t / n) ≤ n * |t / n| := mul_le_mul_of_nonneg_left (by
        rw [w917286, Set.coe_projIcc]
        exact max_le (abs_nonneg _) ((min_le_right _ _).trans (le_abs_self _))) n.cast_nonneg
    _ = |t| := by rw [abs_div, Nat.abs_cast]; field_simp

noncomputable def w617739 (p : P) (t : ℝ) : Germ G z :=
  ⟨fun n => G.w281695 z p (w917286 (t / n)), w549473 G z p t⟩

def w767405 (n : ℕ) : v412880 (Germ G z) :=
  (G.v663963 fun p : Germ G z => p.1 n).v563462 n (Nat.cast_nonneg n)

theorem w470299 (n : ℕ) (p q : Germ G z) : (w767405 G z n).d p q = n * G.d (p.1 n) (q.1 n) := by
  simp [w767405]

theorem w979913 {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in hyperfilter ℕ, (n : ℝ) ≠ 0 ∧ t / n ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop ⌈t⌉₊),
    Nat.hyperfilter_le_atTop (eventually_ne_atTop 0)] with n hn h0
  exact ⟨Nat.cast_ne_zero.2 h0, div_nonneg ht n.cast_nonneg,
    div_le_one_of_le₀ (Nat.ceil_le.1 hn) n.cast_nonneg⟩

def w848504 {Q : Type} (G₁ : v412880 Q) (w617739 : P → ℝ → Q) : Prop :=
  ∀ p p' s t, 0 ≤ s → 0 ≤ t →
    Tendsto (fun n : ℕ => n * G.d (G.w281695 z p (s / n)) (G.w281695 z p' (t / n)))
    (hyperfilter ℕ) (𝓝 (G₁.d (w617739 p s) (w617739 p' t)))

theorem w686946 : ∃ (Q : Type) (G₁ : w615083 Q) (w617739 : P → ℝ → Q), (∀ O, G.v974137 O → G₁.v974137 O) ∧
    (∀ x : w048932 P, G₁.val { x with y := fun v => w617739 (x.y v) 1 } ≤ G.val x) ∧
      w848504 G z G₁.tov412880 w617739 := by
  obtain ⟨F, hF, w245098⟩ := v412880.w326539 (hyperfilter ℕ) (w767405 G z) fun p q => by
    obtain ⟨b, hb⟩ := p.2
    obtain ⟨b', hb'⟩ := q.2
    refine ⟨b + b', .of_forall fun n => ?_⟩
    have h := G.w707229 (p.1 n) z (q.1 n)
    rw [G.v866139 (p.1 n) z] at h
    rw [w470299]
    linarith [mul_le_mul_of_nonneg_left h n.cast_nonneg, hb n, hb' n]
  have hd := v412880.w229311 hF
  refine ⟨Germ G z, ⟨F, w508194 G z, fun p q r hr => ⟨tendsto_nhds_unique (hd _ _)
      (((hd p q).const_mul r).congr fun n => ?_), tendsto_nhds_unique (hd _ _)
      (((hd p q).const_mul (1 - r)).congr fun n => ?_)⟩⟩, w617739 G z,
    fun O hO => w245098 O (.of_forall fun n => v412880.v974137.v563462 (hO.v663963 _) _ _), fun x => ?_,
    fun p p' s t hs ht => (hd _ _).congr' ?_⟩
  · simp only [w470299, w508194, w517151 hr, (G.w765257 _ _ r hr).1]; ring
  · simp only [w470299, w508194, w517151 hr, (G.w765257 _ _ r hr).2]; ring
  · refine le_of_tendsto (hF _) ?_
    filter_upwards [w979913 zero_le_one] with n ⟨hn, h1⟩
    have := G.v964276 x.T (fun _ => z) x.y (fun v => G.w281695 z (x.y v) (1 / n)) h1
      fun v => G.w765257 _ _ _ h1
    rw [G.w995867 x.T (fun _ => z) fun _ _ => rfl, mul_zero, zero_add] at this
    show (n : ℝ) * G.val (w156992 x.T fun v => G.w281695 z (x.y v) (w917286 (1 / n))) ≤ _
    rw [w517151 h1]
    refine (mul_le_mul_of_nonneg_left this n.cast_nonneg).trans_eq ?_
    rw [← mul_assoc, mul_one_div_cancel hn, one_mul]
  · filter_upwards [w979913 hs, w979913 ht] with n hs' ht'
    rw [w470299]
    show (n : ℝ) * G.d (G.w281695 z p (w917286 (s / n))) (G.w281695 z p' (w917286 (t / n))) = _
    rw [w517151 hs'.2, w517151 ht'.2]

namespace w848504
variable {G z} {Q : Type} {G₁ : v412880 Q} {w617739 : P → ℝ → Q} (h : w848504 G z G₁ w617739)
include h

theorem w014641 (p : P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    G₁.d (w617739 p s) (w617739 p t) = |s - t| * G.d z p :=
  tendsto_nhds_unique (h p p s t hs ht) (tendsto_const_nhds.congr' (by
    filter_upwards [w979913 hs, w979913 ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
    rw [w517370 G _ _ hs' ht', ← sub_div, abs_div, Nat.abs_cast]
    field_simp))

theorem w171398 (p p' : P) {t : ℝ} (ht : 0 ≤ t) : G₁.d (w617739 p 0) (w617739 p' t) = t * G.d z p' :=
  tendsto_nhds_unique (h p p' 0 t le_rfl ht) (tendsto_const_nhds.congr' (by
    filter_upwards [w979913 ht] with n ⟨hn, ht'⟩
    rw [zero_div, w583735 _ (w132621 G z p), w087353 G _ _ ht']
    field_simp))

theorem w259407 (p p' : P) : G₁.d (w617739 p 1) (w617739 p' 1) ≤ G.d p p' :=
  le_of_tendsto (h p p' 1 1 zero_le_one zero_le_one) (by
    filter_upwards [w979913 zero_le_one] with n ⟨hn, h1⟩
    exact (mul_le_mul_of_nonneg_left (w253327 G z p p' h1) n.cast_nonneg).trans_eq
      (by field_simp))

theorem w227008 {a b : P} (hab : G.d a b = G.d z a + G.d z b) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : G₁.d (w617739 a s) (w617739 b t) = s * G.d z a + t * G.d z b :=
  tendsto_nhds_unique (h a b s t hs ht) (tendsto_const_nhds.congr' (by
    filter_upwards [w979913 hs, w979913 ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
    have h1 := G.w707229 (G.w281695 z a (s / n)) z (G.w281695 z b (t / n))
    have h2 := G.w707229 a (G.w281695 z a (s / n)) b
    have h3 := G.w707229 (G.w281695 z a (s / n)) (G.w281695 z b (t / n)) b
    rw [G.v866139 _ z, w087353 G _ _ hs', w087353 G _ _ ht'] at h1
    rw [hab, G.v866139 a, w631648 G _ _ hs'] at h2
    rw [w631648 G _ _ ht'] at h3
    rw [le_antisymm h1 (by linarith)]
    field_simp))

theorem w328603 (p q : P) {s t e : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : Tendsto (fun n : ℕ => n * (G.d q (G.w281695 z p (t / n)) - G.d z q)) (hyperfilter ℕ) (𝓝 e)) :
    G₁.d (w617739 q s) (w617739 p t) ^ 2 ≤
      (t * G.d z p) ^ 2 + 2 * (s * G.d z q) * e + (s * G.d z q) ^ 2 := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  have hr := ((((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := s)).mul hi))
    |>.mul_const ((t * G.d z p) ^ 2)).add
      ((((he.pow 2).mul hi).add (he.const_mul (2 * G.d z q))).const_mul s)).add_const
    ((s * G.d z q) ^ 2)
  refine (le_of_tendsto_of_tendsto ((h q p s t hs ht).pow 2) hr ?_).trans_eq (by ring)
  filter_upwards [w979913 hs, w979913 ht] with n ⟨hn, hs'⟩ ⟨_, ht'⟩
  have cn := w339728 G z q hs' (G.w281695 z p (t / n))
  rw [w087353 G _ _ ht'] at cn
  calc _ = (n : ℝ) ^ 2 * G.d (G.w281695 z q (s / n)) (G.w281695 z p (t / n)) ^ 2 := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left cn (sq_nonneg _)
    _ = _ := by field_simp; ring

end w848504

end w668215

end w357961
