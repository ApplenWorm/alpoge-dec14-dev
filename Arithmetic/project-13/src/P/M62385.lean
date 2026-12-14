module

public import P.M56139
public import P.M50206

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace w357961
namespace v887503
open w529494 w919496
variable {L : Type*} [Lattice L] [w529494 L]

theorem w916921 (F G : v887503 L) (r : ℝ) : 0 ≤ w282760 F G r := w858848 ..

theorem w581343 (F G : v887503 L) : Antitone (w282760 F G) := fun _ _ h => w895721 _ (G.w728060 h)

theorem w375710 (F G : v887503 L) : dist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (w282760 F G r + w282760 G F r) := by
  rw [w299754, Real.sq_sqrt]
  exact mul_nonneg two_pos.le (integral_nonneg fun r => add_nonneg (w916921 ..) (w916921 ..))

theorem w569229 {a : L} (ha : ∀ s, 0 ≤ s → a ≤ w529494.shift s a) :
    Monotone fun s => w529494.shift s a := fun s t h => by
  have := (w529494.shift s).monotone (ha (t - s) (sub_nonneg.2 h))
  rwa [← shift_add, add_sub_cancel] at this

theorem w744598 (x : L) {a : L} (ha : ∀ s, 0 ≤ s → a ≤ w529494.shift s a) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (h : ∀ r, rel x (w529494.shift r a) ≤ f r) :
    IntegrableOn (fun r => rel x (w529494.shift r a)) (Ioi 0) := by
  have anti : Antitone fun r => rel x (w529494.shift r a) := fun _ _ h => w895721 _ (w569229 ha h)
  exact Integrable.mono' hf anti.measurable.aestronglyMeasurable
    (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (w858848 ..)]; exact h r)

theorem w113597 (F G : v887503 L) (s : ℝ) (hs : 0 ≤ s) : F.pt ⊓ G.pt ≤ w529494.shift s (F.pt ⊓ G.pt) := by
  rw [OrderIso.map_inf]; exact inf_le_inf (F.chain s hs) (G.chain s hs)

theorem w186558 (F G : v887503 L) (s : ℝ) (hs : 0 ≤ s) : F.pt ⊔ G.pt ≤ w529494.shift s (F.pt ⊔ G.pt) := by
  rw [OrderIso.map_sup]; exact sup_le_sup (F.chain s hs) (G.chain s hs)

def v467638 (F G : v887503 L) : v887503 L where
  pt := F.pt ⊓ G.pt
  chain := w113597 F G
  w342715 := w744598 _ w944690 F.w342715 fun _ => w473026 inf_le_left _
  w217880 := w744598 _ (w113597 F G) (F.w217880.add G.w217880) fun _ => by
    rw [OrderIso.map_inf]; exact w449074 ..

def v479243 (F G : v887503 L) : v887503 L where
  pt := F.pt ⊔ G.pt
  chain := w186558 F G
  w342715 := w744598 _ w944690 (F.w342715.add G.w342715) fun _ => w055940 ..
  w217880 := w744598 _ (w186558 F G) F.w217880 fun r =>
    w895721 _ ((w529494.shift r).monotone le_sup_left)

@[simp] theorem w486578 (F G : v887503 L) : (F.v467638 G).pt = F.pt ⊓ G.pt := rfl
@[simp] theorem w658198 (F G : v887503 L) : (F.v479243 G).pt = F.pt ⊔ G.pt := rfl

theorem w453993 (H A B : v887503 L) :
    dist H (A.v479243 B) ^ 2 + dist H (A.v467638 B) ^ 2 ≤ dist H A ^ 2 + dist H B ^ 2 := by
  have int : ∀ C : v887503 L, IntegrableOn (fun r => w282760 H C r + w282760 C H r) (Ioi 0) :=
    fun C => (w119537 H C).add (w119537 C H)
  simp only [w375710, ← mul_add]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine mul_le_mul_of_nonneg_left (integral_mono ((int _).add (int _)) ((int _).add (int _)) fun r => ?_) two_pos.le
  have h₁ := w982858 H.pt (w529494.shift r A.pt) (w529494.shift r B.pt)
  have h₂ := w982858 (w529494.shift r H.pt) A.pt B.pt
  have h₃ := w391512 A.pt B.pt
  simp only [inf_comm (w529494.shift r H.pt)] at h₂
  simp only [w282760, rel, w658198, w486578, OrderIso.map_inf, OrderIso.map_sup]
  linarith

theorem w049956 (F : v887503 L) (s t : ℝ) :
    rel (w529494.shift s F.pt) (w529494.shift t F.pt) ≤ |s - t| * rank L := by
  rcases le_total s t with h | h
  · rw [w644840 (F.w728060 h)]; exact mul_nonneg (abs_nonneg _) w725575
  · rw [rel, inf_eq_right.2 (F.w728060 h), w439090, w439090, abs_of_nonneg (sub_nonneg.2 h)]
    exact le_of_eq (by ring)

theorem w017907 (F G : v887503 L) (s t : ℝ) :
    dist ((F.shift s).v467638 G) ((F.shift t).v467638 G) ≤ |s - t| * √(rank L) := by
  have key : ∀ s t : ℝ, ((F.shift s).v467638 G).pt ≤ w529494.shift |s - t| ((F.shift t).v467638 G).pt := fun s t => by
    simp only [w486578, w488223, OrderIso.map_inf, ← shift_add]
    exact inf_le_inf (F.w728060 (by linarith [le_abs_self (s - t)])) (G.chain _ (abs_nonneg _))
  exact w980220 (abs_nonneg _) (key s t) (by rw [abs_sub_comm]; exact key t s)

theorem w278460 (F G : v887503 L) : Continuous fun s => (F.shift s).v467638 G :=
  (LipschitzWith.of_dist_le' (K := √(rank L)) fun s t => by
    rw [Real.dist_eq, mul_comm]; exact w017907 F G s t).continuous

theorem w128851 (F G : v887503 L) : Tendsto (fun s => (F.shift s).v467638 G) atTop (𝓝 G) := by
  have sq : ∀ s, dist ((F.shift s).v467638 G) G ^ 2 = 2 * ∫ r in Ioi s, w282760 G F r := fun s => by
    have e : EqOn (fun r => w282760 ((F.shift s).v467638 G) G r + w282760 G ((F.shift s).v467638 G) r) (fun r => w282760 G F (r + s))
        (Ioi 0) := fun r hr => by
      have le := G.chain r (le_of_lt hr)
      simp only [w282760, w486578, w488223, OrderIso.map_inf, ← shift_add]
      rw [w644840 (inf_le_right.trans le), zero_add, rel, rel, inf_left_comm, inf_eq_left.2 le, inf_comm]
    have move := (measurePreserving_add_right volume s).setIntegral_preimage_emb
      (measurableEmbedding_addRight s) (w282760 G F) (Ioi s)
    rw [preimage_add_const_Ioi, sub_self] at move
    rw [w375710, setIntegral_congr_fun measurableSet_Ioi e, move]
  have lim := ((tendsto_integral_Ioi_zero (f := w282760 G F) (μ := volume) tendsto_id).const_mul 2).sqrt
  rw [mul_zero, Real.sqrt_zero] at lim
  exact tendsto_iff_dist_tendsto_zero.2 (lim.congr fun s => by rw [id, ← sq, Real.sqrt_sq dist_nonneg])

end v887503
end w357961
