import P.M96740
import P.M41188

noncomputable section

open Set Filter Topology Polynomial Equiv Complex Real

namespace w439130.w705092.w823593

open w752922

variable {k d : ℕ}

section Frame

variable (hI : w443646) (hP : w734492) (hk : 0 < k)

private def w943838 : w209440 k d → ℝ := (hI k d hk).choose

private def w295935 : w209440 k d × ℂ → ℂ := (hI k d hk).choose_spec.choose

private theorem w126288 : Continuous (w943838 hI hk (d := d)) ∧
    ContinuousOn (w295935 hI hk) {w : w209440 k d × ℂ | w943838 hI hk w.1 < ‖w.2‖} ∧
    ∀ (u : w209440 k d) t, w943838 hI hk u < ‖t‖ → t ≠ 0 ∧ (u.F (t ^ k)).Separable ∧
      BijOn (fun t' => w295935 hI hk (u, t')) {t' | t' ^ k = t ^ k} ((u.F (t ^ k)).rootSet ℂ) :=
  (hI k d hk).choose_spec.choose_spec

private def w841646 (u : w209440 k d) : ℝ := (|w943838 hI hk u| + 1) ^ k

private theorem w254827 (u : w209440 k d) : 1 ≤ w841646 hI hk u :=
  one_le_pow₀ (by linarith [abs_nonneg (w943838 hI hk u)])

private theorem w186207 : Continuous (w841646 hI hk (d := d)) :=
  (((w126288 hI hk).1.abs).add continuous_const).pow k

private theorem w258934 {u : w209440 k d} {t T : ℂ} (ht : t ^ k = T)
    (hT : w841646 hI hk u ≤ ‖T‖) : (u.F T).Separable ∧ (u.F T).IsRoot (w295935 hI hk (u, t)) := by
  obtain ⟨-, hsep, hbij⟩ := (w126288 hI hk).2.2 u t (w971184 hk ht hT)
  subst ht
  refine ⟨hsep, ?_⟩
  have hmem := hbij.mapsTo (show t ∈ {t' | t' ^ k = t ^ k} from rfl)
  rw [mem_rootSet] at hmem
  simpa [aeval_def] using hmem.2

private theorem w527972 {u : w209440 k d} {t t' T : ℂ} (ht : t ^ k = T) (ht' : t' ^ k = T)
    (hT : w841646 hI hk u ≤ ‖T‖) (h : w295935 hI hk (u, t) = w295935 hI hk (u, t')) : t = t' := by
  obtain ⟨-, -, hbij⟩ := (w126288 hI hk).2.2 u t (w971184 hk ht hT)
  exact hbij.injOn (show t ∈ {t'' | t'' ^ k = t ^ k} from rfl)
    (show t' ∈ {t'' | t'' ^ k = t ^ k} by simp [ht, ht']) h

private theorem w200787 {u : w209440 k d} {T : ℂ} (hT : w841646 hI hk u ≤ ‖T‖) :
    (u.F T).Separable := by
  have w404670 : T ≠ 0 := by
    rintro rfl; have := w254827 hI hk u; simp at hT; linarith
  exact (w258934 hI hk (t := w907964 k 0 (log T)) (by rw [w060153 hk, exp_log w404670]) hT).1

private theorem w843259 {X : Type*} [TopologicalSpace X] {s : Set X}
    {u : X → w209440 k d} {t T : X → ℂ} (hu : ContinuousOn u s) (ht : ContinuousOn t s)
    (w462571 : ∀ x ∈ s, t x ^ k = T x) (hT : ∀ x ∈ s, w841646 hI hk (u x) ≤ ‖T x‖) :
    ContinuousOn (fun x => w295935 hI hk (u x, t x)) s :=
  (w126288 hI hk).2.1.comp (hu.prodMk ht) fun x hx => w971184 hk (w462571 x hx) (hT x hx)

private def w743793 (k d : ℕ) : Set (w209440 k d × ℝ × ℝ) := {q | ∀ t, w799124 q.1 q.2.1 t}

include hP hk in
private theorem w966469 {u : w209440 k d} {a : ℝ} (h : ∀ t, w799124 u a t) :
    ∀ᶠ w in 𝓝 (u, a), ∀ t, w799124 w.1 w.2 t := by
  obtain ⟨ρ, hρ⟩ := ((hP k d hk).2.2 u).2.2.1
  have hopen : IsOpen {w : w209440 k d × ℂ | (w.1.F w.2).Separable} := (hP k d hk).2.1
  let m : (w209440 k d × ℝ) × ℝ → w209440 k d × ℂ := fun z => (z.1.1, (⟨z.1.2, z.2⟩ : ℂ))
  have w062960 : Continuous m := by
    refine continuous_fst.fst.prodMk ?_
    exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.snd.prodMk continuous_snd)
  have h1 : ∀ᶠ w in 𝓝 (u, a), ∀ t ∈ Icc (-(|ρ| + 1)) (|ρ| + 1), w799124 w.1 w.2 t := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hm : m ⁻¹' {w : w209440 k d × ℂ | (w.1.F w.2).Separable} ∈ 𝓝 ((u, a), t) :=
      w062960.continuousAt.preimage_mem_nhds (hopen.mem_nhds (h t))
    filter_upwards [hm] with z hz
    exact hz
  have h2 : ∀ᶠ w in 𝓝 (u, a), ∀ T : ℂ, ρ < ‖T‖ → (w.1.F T).Separable :=
    (continuous_fst.continuousAt (x := (u, a))).eventually hρ
  filter_upwards [h1, h2] with w hw1 w503105 t
  by_cases ht : t ∈ Icc (-(|ρ| + 1)) (|ρ| + 1)
  · exact hw1 t ht
  · have ht' : |ρ| + 1 < |t| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with ht | ht
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl ht)
    have w588651 := Complex.abs_im_le_norm (⟨w.2, t⟩ : ℂ)
    exact w503105 _ (by simp only at w588651; linarith [le_abs_self ρ])

include hP hk in
private theorem w011972 : IsOpen (w743793 k d) := by
  refine isOpen_iff_mem_nhds.2 fun q hq => ?_
  exact (continuous_fst.prodMk continuous_snd.fst).continuousAt.eventually
    (w966469 hP hk (u := q.1) (a := q.2.1) hq)

private def depth (u : w209440 k d) (h : ℝ) : ℝ := min h (-w841646 hI hk u)

private def w842031 (z : unitInterval × w743793 k d) : w209440 k d × ℂ :=
  (z.2.1.1, ⟨z.2.1.2.1, depth hI hk z.2.1.1 z.2.1.2.2 +
    (z.1 : ℝ) * (z.2.1.2.2 - depth hI hk z.2.1.1 z.2.1.2.2)⟩)

private theorem w661154 : Continuous (w842031 hI hk (d := d)) := by
  have hf := w186207 hI hk (d := d)
  have w573381 : Continuous fun z : unitInterval × w743793 k d => z.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have h1 : Continuous fun z : unitInterval × w743793 k d => z.2.1.2.2 := w573381.snd.snd
  have h2 : Continuous fun z : unitInterval × w743793 k d => -w841646 hI hk z.2.1.1 :=
    (hf.comp w573381.fst).neg
  unfold w842031 depth
  exact w573381.fst.prodMk (w634737 w573381.snd.fst
    ((h1.min h2).add ((continuous_subtype_val.comp continuous_fst).mul (h1.sub (h1.min h2)))))

private theorem w648659 (z : unitInterval × w743793 k d) :
    ((w842031 hI hk z).1.F (w842031 hI hk z).2).Separable :=
  z.2.2 _

private def w234034 (j : Fin k) (q : w743793 k d) : ℂ :=
  w295935 hI hk (q.1.1, w907964 k j (log ⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩))

private theorem v468783 (u : w209440 k d) (h : ℝ) : depth hI hk u h ≤ -w841646 hI hk u :=
  min_le_right _ _
private theorem w008605 (u : w209440 k d) (a h : ℝ) :
    (⟨a, depth hI hk u h⟩ : ℂ) ∈ slitPlane ∧ w841646 hI hk u ≤ ‖(⟨a, depth hI hk u h⟩ : ℂ)‖ := by
  have h1 := v468783 hI hk u h
  have h2 := w254827 hI hk u
  refine ⟨Or.inr (by simp only; linarith), ?_⟩
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  simp only
  rw [abs_of_neg (by linarith)]
  linarith
private theorem w046971 (j : Fin k) : Continuous (w234034 hI hk (d := d) j) := by
  have w573381 : Continuous fun q : w743793 k d => q.1 := continuous_subtype_val
  have hT : Continuous fun q : w743793 k d => (⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩ : ℂ) :=
    w634737 w573381.snd.fst (w573381.snd.snd.min ((w186207 hI hk).comp w573381.fst).neg)
  have hL : Continuous fun q : w743793 k d => log ⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩ :=
    continuous_iff_continuousAt.2 fun q =>
      hT.continuousAt.clog (w008605 hI hk q.1.1 q.1.2.1 q.1.2.2).1
  rw [← continuousOn_univ]
  refine w843259 hI hk (T := fun q : w743793 k d => (⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩ : ℂ))
    w573381.fst.continuousOn ((w371816 _).comp hL).continuousOn
    (fun q _ => ?_) (fun q _ => (w008605 hI hk q.1.1 q.1.2.1 q.1.2.2).2)
  rw [w060153 hk, exp_log (slitPlane_ne_zero (w008605 hI hk q.1.1 q.1.2.1 q.1.2.2).1)]

private theorem w895929 (j : Fin k) (q : w743793 k d) :
    ((w842031 hI hk (0, q)).1.F (w842031 hI hk (0, q)).2).IsRoot (w234034 hI hk j q) := by
  have hT : (w842031 hI hk (0, q)).2 = ⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩ :=
    Complex.ext rfl (by simp [w842031])
  have sp := w008605 hI hk q.1.1 q.1.2.1 q.1.2.2
  rw [hT]
  exact (w258934 hI hk ((w060153 hk _ _).trans (exp_log (slitPlane_ne_zero sp.1))) sp.2).2

include hP in
private theorem w291872 (j : Fin k) :
    ∃ G : unitInterval × w743793 k d → ℂ, Continuous G ∧
      (∀ z, ((w842031 hI hk z).1.F (w842031 hI hk z).2).IsRoot (G z)) ∧
      ∀ q, G (0, q) = w234034 hI hk j q :=
  w038472 hP hk _ _ (w661154 hI hk) (w046971 hI hk j)
    (w648659 hI hk) (w895929 hI hk j)

include hP in
private def w634164 (j : Fin k) : unitInterval × w743793 k d → ℂ :=
  (w291872 hI hP hk j).choose

open scoped Classical in
private def w361525 (j : Fin k) (q : w209440 k d × ℝ × ℝ) : ℂ :=
  if hq : q ∈ w743793 k d then w634164 hI hP hk j (1, ⟨q, hq⟩) else 0

private theorem w194191 (q : w209440 k d × ℝ × ℝ) (hq : q ∈ w743793 k d) :
    w842031 hI hk (1, ⟨q, hq⟩) = (q.1, ⟨q.2.1, q.2.2⟩) :=
  Prod.ext rfl (Complex.ext rfl (by simp [w842031]))
private theorem w549519 (j : Fin k) {q : w209440 k d × ℝ × ℝ} (hq : q ∈ w743793 k d) :
    (q.1.F ⟨q.2.1, q.2.2⟩).IsRoot (w361525 hI hP hk j q) := by
  have hs := (w291872 hI hP hk (d := d) j).choose_spec.2.1 (1, ⟨q, hq⟩)
  rw [w194191 hI hk q hq] at hs
  simp only [w361525, hq, ↓reduceDIte]
  exact hs

private theorem w908895 (j : Fin k) {q : w209440 k d × ℝ × ℝ} (hq : q ∈ w743793 k d)
    (g : unitInterval → ℂ) (hg : Continuous g)
    (hr : ∀ s, ((w842031 hI hk (s, ⟨q, hq⟩)).1.F (w842031 hI hk (s, ⟨q, hq⟩)).2).IsRoot (g s))
    (h₀ : g 0 = w234034 hI hk j ⟨q, hq⟩) : w361525 hI hP hk j q = g 1 := by
  have hs := (w291872 hI hP hk (d := d) j).choose_spec
  have := w079232 hP hk (A := unitInterval) (c := fun s => w842031 hI hk (s, ⟨q, hq⟩))
    (g₁ := fun s => w634164 hI hP hk j (s, ⟨q, hq⟩)) (g₂ := g)
    ((w661154 hI hk).comp (Continuous.prodMk_left _)) (hs.1.comp (Continuous.prodMk_left _)) hg
    (fun s => w648659 hI hk _) (fun s => hs.2.1 _) hr (x₀ := 0) ((hs.2.2 _).trans h₀.symm)
  simp only [w361525, hq, ↓reduceDIte]
  exact congrFun this 1

private theorem w912968 {q : w209440 k d × ℝ × ℝ} (hq : q ∈ w743793 k d) :
    Function.Injective fun j => w361525 hI hP hk j q := by
  intro j j' h
  simp only [w361525, hq, ↓reduceDIte] at h
  have hs := (w291872 hI hP hk (d := d) j).choose_spec
  have hs' := (w291872 hI hP hk (d := d) j').choose_spec
  have := w079232 hP hk (A := unitInterval) (c := fun s => w842031 hI hk (s, ⟨q, hq⟩))
    (g₁ := fun s => w634164 hI hP hk j (s, ⟨q, hq⟩))
    (g₂ := fun s => w634164 hI hP hk j' (s, ⟨q, hq⟩))
    ((w661154 hI hk).comp (Continuous.prodMk_left _)) (hs.1.comp (Continuous.prodMk_left _))
    (hs'.1.comp (Continuous.prodMk_left _))
    (fun s => w648659 hI hk _) (fun s => hs.2.1 _) (fun s => hs'.2.1 _) (x₀ := 1) h
  have h0 : w234034 hI hk j ⟨q, hq⟩ = w234034 hI hk j' ⟨q, hq⟩ :=
    (hs.2.2 ⟨q, hq⟩).symm.trans ((congrFun this 0).trans (hs'.2.2 ⟨q, hq⟩))
  unfold w234034 at h0
  have sp := w008605 hI hk q.1 q.2.1 q.2.2
  have w462571 : ∀ m : ℤ, w907964 k m (log ⟨q.2.1, depth hI hk q.1 q.2.2⟩) ^ k =
      ⟨q.2.1, depth hI hk q.1 q.2.2⟩ := fun m =>
    (w060153 hk _ _).trans (exp_log (slitPlane_ne_zero sp.1))
  have hm := w955549 hk (w527972 hI hk (w462571 _) (w462571 _) sp.2 h0)
  have hj := j.2
  have hj' := j'.2
  unfold Int.ModEq at hm
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj')] at hm
  exact Fin.ext (by exact_mod_cast hm)

private theorem w092028 {q : w209440 k d × ℝ × ℝ} (hq : q ∈ w743793 k d) :
    BijOn (fun j => w361525 hI hP hk j q) univ ((q.1.F ⟨q.2.1, q.2.2⟩).rootSet ℂ) := by
  have w713276 : q.1.F ⟨q.2.1, q.2.2⟩ ≠ 0 := (hq q.2.2).ne_zero
  have hmaps : MapsTo (fun j => w361525 hI hP hk j q) univ ((q.1.F ⟨q.2.1, q.2.2⟩).rootSet ℂ) :=
    fun j _ => (mem_rootSet_of_ne w713276).2 (by
      rw [coe_aeval_eq_eval]; exact w549519 hI hP hk j hq)
  have hinj := w912968 hI hP hk hq
  refine ⟨hmaps, hinj.injOn, ?_⟩
  have w795580 : (q.1.F ⟨q.2.1, q.2.2⟩).natDegree = k := ((hP k d hk).2.2 q.1).1 _ |>.2
  have hcard : ((q.1.F ⟨q.2.1, q.2.2⟩).rootSet ℂ).ncard ≤ k := by
    have : ((q.1.F ⟨q.2.1, q.2.2⟩).rootSet ℂ).ncard = (q.1.F ⟨q.2.1, q.2.2⟩).natDegree := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
        card_rootSet_eq_natDegree (hq q.2.2) (IsAlgClosed.splits _)]
    exact (this.trans w795580).le
  have := Set.eq_of_subset_of_ncard_le (image_subset_iff.2 hmaps) (by
    rw [ncard_image_of_injective _ hinj, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hcard) (rootSet_finite _ _)
  intro y hy
  rw [← this] at hy
  exact hy

private theorem w716542 (j : Fin k) {q : w209440 k d × ℝ × ℝ} (hq : q ∈ w743793 k d) :
    ContinuousAt (w361525 hI hP hk j) q := by
  refine ContinuousOn.continuousAt ?_ ((w011972 (d := d) hP hk).mem_nhds hq)
  rw [continuousOn_iff_continuous_domRestrict]
  have hs := (w291872 hI hP hk (d := d) j).choose_spec
  have : (w743793 k d).domRestrict (w361525 hI hP hk j) = fun q' => w634164 hI hP hk j (1, q') := by
    funext q'
    simp [w361525, q'.2]
  rw [this]
  exact hs.1.comp (Continuous.prodMk_right 1)

private theorem w506922 (j : Fin k) {u : w209440 k d} {x h : ℝ} (hx : ∀ t, w799124 u x t)
    (hh : h ≤ -w841646 hI hk u) :
    w361525 hI hP hk j (u, x, h) = w295935 hI hk (u, w907964 k j (log ⟨x, h⟩)) := by
  have hq : (u, x, h) ∈ w743793 k d := hx
  have hd : depth hI hk u h = h := min_eq_left hh
  have w005232 : ∀ s, w842031 hI hk (s, ⟨(u, x, h), hq⟩) = w842031 hI hk (0, ⟨(u, x, h), hq⟩) := by
    intro s; simp only [w842031, hd, sub_self, mul_zero]
  rw [w908895 hI hP hk j hq (fun _ => w234034 hI hk j ⟨(u, x, h), hq⟩) continuous_const
    (fun s => by rw [w005232 s]; exact w895929 hI hk j _) rfl]
  simp only [w234034, hd]

private theorem w430567 (j : Fin k) {u : w209440 k d} {a h : ℝ} (ha : w841646 hI hk u ≤ a) :
    w361525 hI hP hk j (u, a, h) = w295935 hI hk (u, w907964 k j (log ⟨a, h⟩)) := by
  have w965006 : ∀ t : ℝ, w841646 hI hk u ≤ ‖(⟨a, t⟩ : ℂ)‖ := fun t =>
    ha.trans ((le_abs_self a).trans (abs_re_le_norm ⟨a, t⟩))
  have hq : (u, a, h) ∈ w743793 k d := fun t => w200787 hI hk (w965006 t)
  have hpos : 0 < a := zero_lt_one.trans_le ((w254827 hI hk u).trans ha)
  set T : unitInterval → ℂ := fun s => (w842031 hI hk (s, ⟨(u, a, h), hq⟩)).2 with hT
  have w236722 : Continuous T :=
    continuous_snd.comp ((w661154 hI hk).comp (continuous_id.prodMk continuous_const))
  have w295790 : ∀ s, T s ∈ slitPlane := fun s => Or.inl hpos
  have w404670 : ∀ s, T s ≠ 0 := fun s => slitPlane_ne_zero (w295790 s)
  have hLc : Continuous fun s => w907964 k j (log (T s)) :=
    (w371816 _).comp
      (continuous_iff_continuousAt.2 fun s => (continuousAt_clog (w295790 s)).comp w236722.continuousAt)
  have w462571 : ∀ s, w907964 k j (log (T s)) ^ k = T s := fun s => by
    rw [w060153 hk, exp_log (w404670 s)]
  rw [w908895 hI hP hk j hq (fun s => w295935 hI hk (u, w907964 k j (log (T s))))
    (continuousOn_univ.1 (w843259 hI hk continuousOn_const hLc.continuousOn
      (fun s _ => w462571 s) (fun s _ => w965006 _)))
    (fun s => (w258934 hI hk (w462571 s) (w965006 _)).2) (by simp [hT, w842031, w234034])]
  simp [hT, w842031]

private theorem w539214 (j : Fin k) {u : w209440 k d} {a h : ℝ} (ha : w841646 hI hk u ≤ a)
    (hh : 0 < h) :
    w361525 hI hP hk j (u, -a, h) = w295935 hI hk (u, w907964 k (j - 1) (log ⟨-a, h⟩)) := by
  have w965006 : ∀ t : ℝ, w841646 hI hk u ≤ ‖(⟨-a, t⟩ : ℂ)‖ := fun t =>
    ha.trans ((le_abs_self a).trans (by simpa using abs_re_le_norm (⟨-a, t⟩ : ℂ)))
  have hq : (u, -a, h) ∈ w743793 k d := fun t => w200787 hI hk (w965006 t)
  have hpos : 0 < a := zero_lt_one.trans_le ((w254827 hI hk u).trans ha)
  set T : unitInterval → ℂ := fun s => (w842031 hI hk (s, ⟨(u, -a, h), hq⟩)).2 with hT
  have w236722 : Continuous T :=
    continuous_snd.comp ((w661154 hI hk).comp (continuous_id.prodMk continuous_const))
  have w295790 : ∀ s, -T s ∈ slitPlane := fun s => Or.inl (by simp [hT, w842031, hpos])
  have w404670 : ∀ s, T s ≠ 0 := fun s => neg_ne_zero.1 (slitPlane_ne_zero (w295790 s))
  have hLc : Continuous fun s => w907964 k j (log (-T s) - π * I) :=
    (w371816 _).comp ((continuous_iff_continuousAt.2 fun s =>
      ContinuousAt.comp (g := log) (f := fun s => -T s) (continuousAt_clog (w295790 s)) w236722.neg.continuousAt).sub continuous_const)
  have w462571 : ∀ s, w907964 k j (log (-T s) - π * I) ^ k = T s := fun s => by
    rw [w060153 hk, Complex.exp_sub, exp_log (neg_ne_zero.2 (w404670 s)), exp_pi_mul_I]
    ring
  have w535351 : depth hI hk u h < 0 :=
    (min_le_right _ _).trans_lt (by linarith [w254827 hI hk u])
  rw [w908895 hI hP hk j hq (fun s => w295935 hI hk (u, w907964 k j (log (-T s) - π * I)))
    (continuousOn_univ.1 (w843259 hI hk continuousOn_const hLc.continuousOn
      (fun s _ => w462571 s) (fun s _ => w965006 _)))
    (fun s => (w258934 hI hk (w462571 s) (w965006 _)).2)]
  · have h1 : T 1 = ⟨-a, h⟩ := by simp [hT, w842031]
    simp only [h1]
    rw [w131063 (T := ⟨-a,         h⟩) hh, w559610]
  · have h0 : T 0 = ⟨-a, depth hI hk u h⟩ := by simp [hT, w842031]
    simp only [h0]
    rw [w234475 (T := ⟨-a, depth hI hk           u h⟩) w535351]
    rfl
private def w432725 (u : w209440 k d) (a b h : ℝ) (σ : Perm (Fin k)) : Prop :=
  ∀ j, ∃ η : ℝ → ℂ, ContinuousOn η (Icc a b) ∧ (∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x)) ∧
    η a = w361525 hI hP hk j (u, a, h) ∧ η b = w361525 hI hP hk (σ j) (u, b, h)

private theorem w809734 {u : w209440 k d} {a b h : ℝ} (hA : w668408 u a b h) :
    ∃ σ, w432725 hI hP hk u a b h σ := by
  classical
  have hla : (u, a, h) ∈ w743793 k d := fun t => (hA.2.1 t).1
  have hlb : (u, b, h) ∈ w743793 k d := fun t => (hA.2.1 t).2
  have hc : Continuous fun x : ℝ => (u, (⟨x, h⟩ : ℂ)) := continuous_const.prodMk (w634737 continuous_id continuous_const)
  have key : ∀ j, ∃ η : ℝ → ℂ, ContinuousOn η (Icc a b) ∧
      (∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x)) ∧ η a = w361525 hI hP hk j (u, a, h) := by
    intro j
    have hmem : ∀ s : unitInterval, a + (s : ℝ) * (b - a) ∈ Icc a b := fun s =>
      ⟨le_add_of_nonneg_right (mul_nonneg s.2.1 (sub_nonneg.2 hA.1)), by
        nlinarith [s.2.1, s.2.2, sub_nonneg.2 hA.1]⟩
    obtain ⟨G, hG, w793207, w736210⟩ := w038472 hP hk (A := Unit)
      (fun z => (u, (⟨a + (z.1 : ℝ) * (b - a), h⟩ : ℂ))) (fun _ => w361525 hI hP hk j (u, a, h))
      (hc.comp ((continuous_const.add (continuous_subtype_val.mul continuous_const)).comp
        continuous_fst)) continuous_const (fun z => hA.2.2 _ (hmem z.1))
      (fun _ => by simpa using w549519 hI hP hk j hla)
    refine ⟨fun x => G (projIcc 0 1 zero_le_one ((x - a) / (b - a)), ()), ?_, ?_, ?_⟩
    · exact (hG.comp ((continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const _)).prodMk
        continuous_const)).continuousOn
    · intro x hx
      have := w793207 (projIcc 0 1 zero_le_one ((x - a) / (b - a)), ())
      simpa only [w561200 hx] using this
    · simpa using w736210 ()
  choose η hη hr ha using key
  have hb : ∀ j, ∃ j', η j b = w361525 hI hP hk j' (u, b, h) := by
    intro j
    obtain ⟨j', -, hj'⟩ := (w092028 hI hP hk hlb).2.2
      ((mem_rootSet_of_ne (hA.2.2 b ⟨hA.1, le_rfl⟩).ne_zero).2
        (by rw [coe_aeval_eq_eval]; exact hr j b ⟨hA.1, le_rfl⟩))
    exact ⟨j', hj'.symm⟩
  choose τ hτ using hb
  have hinj : Function.Injective τ := by
    intro j j' e
    have w501435 : MapsTo (fun x => a + b - x) (Icc a b) (Icc a b) := fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have w652731 : Continuous fun x : ℝ => a + b - x := continuous_const.sub continuous_id
    have := w275855 hP hk hA.1 (c := fun x => (u, (⟨a + b - x, h⟩ : ℂ)))
      (g₁ := fun x => η j (a + b - x)) (g₂ := fun x => η j' (a + b - x))
      (hc.comp w652731).continuousOn ((hη j).comp w652731.continuousOn w501435)
      ((hη j').comp w652731.continuousOn w501435) (fun x hx => hA.2.2 _ (w501435 hx))
      (fun x hx => hr j _ (w501435 hx)) (fun x hx => hr j' _ (w501435 hx))
      (by show η j (a + b - a) = η j' (a + b - a); rw [add_sub_cancel_left, hτ, hτ, e])
    simp only [add_sub_cancel_right] at this
    exact w912968 hI hP hk hla ((ha j).symm.trans (this.trans (ha j')))
  exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj),
    fun j => ⟨η j, hη j, hr j, ha j, hτ j⟩⟩

open scoped Classical in
private def w747749 (u : w209440 k d) (a b h : ℝ) : Perm (Fin k) :=
  if H : ∃ σ, w432725 hI hP hk u a b h σ then H.choose else 1

private theorem w120422 {u : w209440 k d} {a b h : ℝ} (hA : w668408 u a b h) :
    w432725 hI hP hk u a b h (w747749 hI hP hk u a b h) := by
  unfold w747749
  split_ifs with H
  · exact H.choose_spec
  · exact absurd (w809734 hI hP hk hA) H

private theorem w387196 {u : w209440 k d} {a b h : ℝ} (hA : w668408 u a b h) {j j' : Fin k}
    {η : ℝ → ℂ} (hη : ContinuousOn η (Icc a b)) (hr : ∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x))
    (ha : η a = w361525 hI hP hk j (u, a, h)) (hb : η b = w361525 hI hP hk j' (u, b, h)) :
    w747749 hI hP hk u a b h j = j' := by
  obtain ⟨η', w018422, hr', ha', hb'⟩ := w120422 hI hP hk hA j
  have e := w275855 hP hk hA.1 (c := fun x => (u, (⟨x, h⟩ : ℂ)))
    (continuous_const.prodMk (w634737 continuous_id continuous_const)).continuousOn w018422 hη
    (fun x hx => hA.2.2 x hx) hr' hr (ha'.trans ha.symm)
  exact w912968 hI hP hk (q := (u, b, h)) (fun t => (hA.2.1 t).2) (hb'.symm.trans (e.trans hb))

private theorem w102368 (u : w209440 k d) :
    ∀ᶠ h in atBot, ∀ a b, w668408 u a b h → w747749 hI hP hk u a b h = 1 := by
  filter_upwards [eventually_le_atBot (-w841646 hI hk u)] with h hh a b hA
  have hneg : h < 0 := hh.trans_lt (by linarith [w254827 hI hk u])
  have w965006 : ∀ x : ℝ, w841646 hI hk u ≤ ‖(⟨x, h⟩ : ℂ)‖ := fun x => by
    have := abs_im_le_norm (⟨x, h⟩ : ℂ)
    simp only at this
    linarith [neg_le_abs h]
  have w295790 : ∀ x : ℝ, (⟨x, h⟩ : ℂ) ∈ slitPlane := fun x => Or.inr hneg.ne
  refine Equiv.ext fun j => ?_
  have w462571 : ∀ x : ℝ, w907964 k j (log ⟨x, h⟩) ^ k = ⟨x, h⟩ := fun x => by
    rw [w060153 hk, exp_log (slitPlane_ne_zero (w295790 x))]
  have hLc : Continuous fun x : ℝ => w907964 k j (log ⟨x, h⟩) :=
    (w371816 _).comp (continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (g := Complex.log) (continuousAt_clog (w295790 x)) (w634737 continuous_id continuous_const).continuousAt)
  rw [Perm.one_apply]
  exact w387196 hI hP hk hA (η := fun x => w295935 hI hk (u, w907964 k j (log ⟨x, h⟩)))
    (w843259 hI hk continuousOn_const hLc.continuousOn (fun x _ => w462571 x)
      (fun x _ => w965006 x))
    (fun x _ => (w258934 hI hk (w462571 x) (w965006 x)).2)
    (w506922 hI hP hk j (fun t => (hA.2.1 t).1) hh).symm
    (w506922 hI hP hk j (fun t => (hA.2.1 t).2) hh).symm

private theorem w922311 (u : w209440 k d) : ∀ᶠ a in atTop, w668408 u (-a) a a ∧
    ∀ j j', (w747749 hI hP hk u (-a) a a).SameCycle j j' := by
  filter_upwards [eventually_ge_atTop (w841646 hI hk u)] with a ha
  have hpos : 0 < a := zero_lt_one.trans_le ((w254827 hI hk u).trans ha)
  have w795422 : ∀ x t : ℝ, |x| = a → w841646 hI hk u ≤ ‖(⟨x, t⟩ : ℂ)‖ := fun x t hx => by
    have := abs_re_le_norm (⟨x, t⟩ : ℂ)
    simp only at this
    linarith
  have w588651 : ∀ x : ℝ, w841646 hI hk u ≤ ‖(⟨x, a⟩ : ℂ)‖ := fun x => by
    have := abs_im_le_norm (⟨x, a⟩ : ℂ)
    simp only at this
    rw [abs_of_pos hpos] at this
    linarith
  have hA : w668408 u (-a) a a := ⟨by linarith, fun t =>
    ⟨w200787 hI hk (w795422 _ t (by simp [abs_of_pos hpos])),
      w200787 hI hk (w795422 _ t (abs_of_pos hpos))⟩,
    fun x _ => w200787 hI hk (w588651 x)⟩
  refine ⟨hA, ?_⟩
  set σ := w747749 hI hP hk u (-a) a a with hσ
  have w295790 : ∀ x : ℝ, (⟨x, a⟩ : ℂ) ∈ slitPlane := fun x => Or.inr hpos.ne'
  have w462571 : ∀ (m : ℤ) (x : ℝ), w907964 k m (log ⟨x, a⟩) ^ k = ⟨x, a⟩ := fun m x => by
    rw [w060153 hk, exp_log (slitPlane_ne_zero (w295790 x))]
  have w424931 : ∀ j : Fin k, ((σ j : ℕ) : ℤ) ≡ (j : ℤ) - 1 [ZMOD k] := by
    intro j
    have hLc : Continuous fun x : ℝ => w907964 k ((j : ℤ) - 1) (log ⟨x, a⟩) :=
      (w371816 _).comp (continuous_iff_continuousAt.2 fun x =>
        ContinuousAt.comp (g := Complex.log) (continuousAt_clog (w295790 x)) (w634737 continuous_id continuous_const).continuousAt)
    obtain ⟨η', w018422, hr', ha', hb'⟩ := w120422 hI hP hk hA j
    have e := w275855 hP hk hA.1 (c := fun x => (u, (⟨x, a⟩ : ℂ)))
      (g₂ := fun x => w295935 hI hk (u, w907964 k ((j : ℤ) - 1) (log ⟨x, a⟩)))
      (continuous_const.prodMk (w634737 continuous_id continuous_const)).continuousOn w018422
      (w843259 hI hk continuousOn_const hLc.continuousOn (fun x _ => w462571 _ x)
        (fun x _ => w588651 x))
      (fun x hx => hA.2.2 x hx) hr' (fun x _ => (w258934 hI hk (w462571 _ x) (w588651 x)).2)
      (ha'.trans (w539214 hI hP hk j ha hpos))
    rw [hb', w430567 hI hP hk _ ha] at e
    exact w955549 hk (w527972 hI hk (w462571 _ a) (w462571 _ a) (w588651 a) e)
  have w453135 : ∀ (n : ℕ) (j : Fin k), (((σ ^ n) j : ℕ) : ℤ) ≡ (j : ℤ) - n [ZMOD k] := by
    intro n
    induction n with
    | zero => intro j; simp [Int.ModEq.refl]
    | succ n ih =>
      intro j
      rw [pow_succ', Perm.mul_apply]
      have := (w424931 ((σ ^ n) j)).trans ((ih j).sub_right 1)
      push_cast
      convert this using 1
      ring
  intro j j'
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = ((j : ℤ) - j') % k :=
    ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ hk'.ne')⟩
  refine ⟨n, ?_⟩
  rw [zpow_natCast]
  apply Fin.ext
  have h1 := w453135 n j
  rw [hn] at h1
  have h2 : (j : ℤ) - ((j : ℤ) - j') % k ≡ j' [ZMOD k] := by
    have h3 : (j : ℤ) - ((j : ℤ) - j') % k ≡ (j : ℤ) - ((j : ℤ) - j') [ZMOD k] :=
      Int.ModEq.sub_left _ (Int.mod_modEq _ _)
    simpa using h3
  have h4 := h1.trans h2
  have e1 := Int.emod_eq_of_lt (a := (((σ ^ n) j : ℕ) : ℤ)) (b := (k : ℤ))
    (by positivity) (by exact_mod_cast ((σ ^ n) j).2)
  have e2 := Int.emod_eq_of_lt (a := ((j' : ℕ) : ℤ)) (b := (k : ℤ)) (by positivity)
    (by exact_mod_cast j'.2)
  unfold Int.ModEq at h4
  omega

private def v761929 : Frame k d where
  Y := w361525 hI hP hk
  M := w747749 hI hP hk
  line _ _ _ hl := ⟨w092028 hI hP hk hl, fun j => w716542 hI hP hk j hl,
    w966469 hP hk hl⟩
  cross _ _ _ _ j hA := w120422 hI hP hk hA j
  low := w102368 hI hP hk
  top := w922311 hI hP hk

end Frame

theorem w982977 : w459306 := fun hI hP _ _ hk => ⟨v761929 hI hP hk⟩

end w439130.w705092.w823593
