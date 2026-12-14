import P.M11548
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

namespace w761229

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def shift (a : Derivation ℤ F F) (X : Frame Ω F) (θ : F) : Derivation ℤ F F :=
  a - θ • X.D.restrictScalars ℤ

theorem w921992 (a : Derivation ℤ F F) (X : Frame Ω F) (θ f : F) :
    shift a X θ f = a f - θ * X.D f := by
  simp [shift]

def w578634 (X : Frame Ω F) (e : F) : Derivation ℤ F F := e • X.D.restrictScalars ℤ

theorem w593970 (X : Frame Ω F) (e f : F) : w578634 X e f = e * X.D f := by
  simp [w578634]

theorem w715518 (X : Frame Ω F) (e : F) (c : Ω) : w578634 X e (algebraMap Ω F c) = 0 := by
  simp [w593970]

theorem w742224 (a : Derivation ℤ F F) (X : Frame Ω F) (θ : F) (c : Ω) :
    shift a X θ (algebraMap Ω F c) = a (algebraMap Ω F c) := by
  simp [w921992]

theorem w372669 (a : Derivation ℤ F F) (X : Frame Ω F) {p : F} (hp : X.D p ≠ 0) :
    shift a X (a p / X.D p) p = 0 := by
  rw [w921992, div_mul_cancel₀ _ hp, sub_self]

theorem w189339 {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F} (hl : w076961 d a) {b : Valuation Ω ℝ≥0}
    (hd : ∀ c, b (d c) ≤ b c) {w : Valuation F ℝ≥0} (hw : ∀ c, w (algebraMap Ω F c) = b c) (X : Frame Ω F)
    (θ : F) (c : Ω) : w (shift a X θ (algebraMap Ω F c)) ≤ b c := by
  rw [w742224, hl c, hw]
  exact hd c

theorem w731939 {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} (X : Frame Ω F) (e : F) (c : Ω) :
    w (w578634 X e (algebraMap Ω F c)) ≤ b c := by
  rw [w715518, map_zero]
  exact zero_le

theorem w005089 {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} (hw : ∀ c, w (algebraMap Ω F c) = b c)
    {p q : F} {c : Ω} (hc0 : c ≠ 0) (hpq : p * q = algebraMap Ω F c) (δ : Derivation ℤ F F)
    (hc : w (δ (algebraMap Ω F c)) ≤ b c) (hp : w (δ p) ≤ w p) : w (δ q) ≤ w q := by
  have h0 : p * q ≠ 0 := by rw [hpq]; exact (map_ne_zero _).2 hc0
  have e : p * δ q = δ (algebraMap Ω F c) - q * δ p := by
    rw [← hpq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have h1 : w p * w (δ q) ≤ w p * w q := by
    rw [← map_mul, e]
    refine (Valuation.map_sub _ _ _).trans (max_le (hc.trans ?_) ?_)
    · rw [← hw, ← hpq, map_mul]
    · rw [map_mul, mul_comm (w p)]
      exact mul_le_mul_right hp _
  exact le_of_mul_le_mul_left h1 (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (left_ne_zero_of_mul h0)))

theorem w065658 {K : Type} [Field K] [Algebra L K] [w030724 L K] (hC : w325526) (P : w877358 L K) {g : K}
    (h : P.v121985 g = 1) (c : L) : g ≠ algebraMap L K c := by
  rintro rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, P.v511322] at h
    exact absurd h (by norm_num)
  · rw [hC.w041664 L K P c hc] at h
    exact absurd h (by norm_num)

theorem w270564 {S : w753444 L} {M : w289150 Ω F S} {b : Valuation Ω ℝ≥0} (hM : w690427 b M) {β : S.w931005}
    (hn : β ∈ S.v259673) : ∃ c : Ω, M.par β ≠ 0 ∧ (M.par β)⁻¹ = M.par (S.w224517 β) * algebraMap Ω F c := by
  obtain ⟨c, hc0, -, hpq⟩ := (hM.par β).2.2 hn
  have h0 : M.par β * M.par (S.w224517 β) ≠ 0 := by rw [hpq]; exact (map_ne_zero _).2 hc0
  refine ⟨c⁻¹, left_ne_zero_of_mul h0, ?_⟩
  rw [map_inv₀, ← hpq, mul_inv, ← mul_assoc, mul_comm (M.par (S.w224517 β)), mul_assoc,
    mul_inv_cancel₀ (right_ne_zero_of_mul h0), mul_one]

omit [Algebra L Ω] in
theorem w720259 {S : w753444 L} (M : w289150 Ω F S) (X : Frame Ω F) (a : Derivation ℤ F F) (β : S.w931005)
    (hD : X.D (M.par β) ≠ 0) (θ : F) :
    (a (M.par β) / X.D (M.par β) - θ) / M.gen X β =
      shift a X θ (M.par β) / (if β ∈ S.v259673 then M.par β else 1) := by
  rw [w289150.gen, w921992, div_div_eq_mul_div, sub_mul, div_mul_cancel₀ _ hD]

variable [w030724 Ω F] {t : Ω}

theorem w274511 (hC : w325526) (y : w877358 Ω F) {z : F} (hz : y.v121985 z = 1) (δ : Derivation ℤ F F)
    (e : Derivation ℤ Ω Ω) (he : ∀ c, δ (algebraMap Ω F c) = algebraMap Ω F (e c)) (h : y.v494659 0 (δ z))
    {o : F} (ho : y.v494659 0 o) : y.v494659 0 (δ o) := by
  have hk := (hC.w078483 Ω F y z δ e hz he).1.2 ((hC.w130204 Ω F y _).2 h)
  exact (hC.w130204 Ω F y _).1 (hk o ((hC.w130204 Ω F y o).2 ho))

theorem v606587 (k : w032377) (hB : v696127 L t) (X : Frame Ω F) (b : w267866 L t) {S : w753444 L} {M : w289150 Ω F S}
    (hM : w690427 b.1 M) (β : S.w931005) (δ : Derivation ℤ F F) (hc : ∀ c, M.v β.1 (δ (algebraMap Ω F c)) ≤ b.1 c)
    (hp : M.v β.1 (δ (M.par β)) ≤ 1) (g : F) : M.v β.1 (δ g) ≤ M.v β.1 g := by
  have hG := ((k.model.vertex L Ω F t hB X b S M hM β.1).1 (M.par β) (hM.par β).1.2.1
    (fun c => w065658 k.w482450 β.2 (hM.par β).2.1 c)).1
  exact (k.w290733 L Ω F t hB b (M.v β.1) (M.par β) hG).2.1 δ hc hp g

theorem w457927 (k : w032377) (hB : v696127 L t) (X : Frame Ω F) (b : w267866 L t) {S : w753444 L}
    {M : w289150 Ω F S} (hM : w690427 b.1 M) (β : S.w931005) (δ : Derivation ℤ F F)
    (hc : ∀ i c, M.v i (δ (algebraMap Ω F c)) ≤ b.1 c) (h1 : M.v β.1 (δ (M.par β)) ≤ 1)
    (h2 : β ∈ S.v259673 → M.v (S.w224517 β).1 (δ (M.par β)) ≤ M.v (S.w224517 β).1 (M.par β)) {o : F}
    (ho : o ∈ M.v129527 β) : M.v β.1 (δ o) ≤ 1 ∧ M.v (S.w224517 β).1 (δ o) ≤ 1 := by
  refine ⟨(v606587 k hB X b hM β δ (hc _) h1 o).trans ho.2.1, ?_⟩
  by_cases hn : β ∈ S.v259673
  · obtain ⟨c, hc0, -, hpq⟩ := (hM.par β).2.2 hn
    have hq : M.v (S.w224517 β).1 (δ (M.par (S.w224517 β))) ≤ 1 :=
      (w005089 (hM.ext _) hc0 hpq δ (hc _ c) (h2 hn)).trans (hM.par (S.w224517 β)).1.2.1
    exact (v606587 k hB X b hM (S.w224517 β) δ (hc _) hq o).trans ho.2.2
  · have e : S.w224517 β = β := S.w104225.1 hn
    rw [e]
    exact (v606587 k hB X b hM β δ (hc _) h1 o).trans ho.2.1

theorem w748068 (k : w032377) (hB : v696127 L t) (X : Frame Ω F) (b : w267866 L t) {S : w753444 L}
    {M : w289150 Ω F S} (hM : w690427 b.1 M) (β : S.w931005) {x : w877358 Ω F} (hx : M.Over x β) :
    x.v121985 (M.par β - algebraMap Ω F (x.val (M.par β))) = 1 :=
  ((k.model.coord L Ω F t hB X b S M hM β).1 x hx).2

theorem w565097 (k : w032377) (hB : v696127 L t) (X : Frame Ω F) (b : w267866 L t) {S : w753444 L}
    {M : w289150 Ω F S} (hM : w690427 b.1 M) (β : S.w931005) : X.D (M.par β) ≠ 0 := by
  obtain ⟨x, hx⟩ := (k.v034729 hB X hM).w571671 β
  have h := X.w489988 k.w482450.w041664 k.w482450.w348956 k.w482450.w302471 x
    (w748068 k hB X b hM β hx)
  simpa using h

theorem w790686 (k : w032377) (hB : v696127 L t) (X : Frame Ω F) (b : w267866 L t) {S : w753444 L}
    {M : w289150 Ω F S} (hM : w690427 b.1 M) (a : Derivation ℤ F F) :
    ∃ f, ∀ i, M.v i (shift a X f (M.z i)) ≤ 1 := by
  have hz : ∀ i, X.D (M.z i) ≠ 0 := fun i => (k.model.vertex L Ω F t hB X b S M hM i).2.2
  have hw : ∀ i, M.v i (X.D (M.z i)) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hz i)
  have := S.pos
  let s : ℝ≥0 := Finset.univ.inf' Finset.univ_nonempty fun i => (M.v i (X.D (M.z i)))⁻¹
  have hs : 0 < s := (Finset.lt_inf'_iff _).2 fun i _ => inv_pos.2 (zero_lt_iff.2 (hw i))
  have hM' := k.v034729 hB X hM
  obtain ⟨f, hf⟩ := k.approx L Ω F b.1 (k.v830802 hB b) S.ι M.v hM.inj (fun i => ⟨hM.ext i, hM'.group i⟩)
    (fun i => a (M.z i) / X.D (M.z i)) s hs
  refine ⟨f, fun i => ?_⟩
  have e : shift a X f (M.z i) = X.D (M.z i) * (a (M.z i) / X.D (M.z i) - f) := by
    rw [w921992, mul_sub, mul_div_cancel₀ _ (hz i)]
    ring
  rw [e, map_mul, Valuation.map_sub_swap]
  calc M.v i (X.D (M.z i)) * M.v i (f - a (M.z i) / X.D (M.z i))
      ≤ M.v i (X.D (M.z i)) * s := mul_le_mul_right (hf i).le _
    _ ≤ M.v i (X.D (M.z i)) * (M.v i (X.D (M.z i)))⁻¹ :=
      mul_le_mul_right (Finset.inf'_le _ (Finset.mem_univ i)) _
    _ = 1 := mul_inv_cancel₀ (hw i)

end w761229

open w761229 in
theorem w573197 : w656858 := by
  intro k _ L Ω F _ _ _ _ _ _ t hB X b S M hM d a hl hd
  have w800729 : ∀ θ i c, M.v i (shift a X θ (algebraMap Ω F c)) ≤ b.1 c :=
    fun θ i c => w189339 hl hd (hM.ext i) X θ c
  have w789970 : ∀ e i c, M.v i (w578634 X e (algebraMap Ω F c)) ≤ b.1 c := fun e i c => w731939 X e c
  have hD : ∀ β, X.D (M.par β) ≠ 0 := w565097 k hB X b hM
  refine ⟨?_, fun β => ⟨?_, ?_⟩⟩
  · obtain ⟨f, hf⟩ := w790686 k hB X b hM a
    have key : ∀ i g, M.v i (shift a X f g) ≤ M.v i g := fun i g =>
      (k.w290733 L Ω F t hB b (M.v i) (M.z i) (k.model.vertex L Ω F t hB X b S M hM i).2.1).2.1 _
        (w800729 f i) (hf i) g
    refine ⟨f, fun β => ?_⟩
    rw [w720259 M X a β (hD β)]
    have fin : ∀ i, M.v i (M.par β) ≤ 1 →
        M.v i (shift a X f (M.par β) / (if β ∈ S.v259673 then M.par β else 1)) ≤ 1 := by
      intro i hi
      split_ifs with hn
      · obtain ⟨c, hp0, -⟩ := w270564 hM hn
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hp0))).2 (key i _)
      · rw [div_one]
        exact (key i _).trans hi
    exact ⟨fin _ (hM.par β).1.2.1, fin _ (hM.par β).1.2.2⟩
  · intro y hy
    have hz : y.v121985 y.v901826 = 1 := y.w768506 k.w482450.w477299
    have hDz : X.D y.v901826 ≠ 0 :=
      X.w489988 k.w482450.w041664 k.w482450.w348956 k.w482450.w302471 y hz
    have hk : y.v494659 0 (shift a X (a y.v901826 / X.D y.v901826) (M.par β)) :=
      w274511 k.w482450 y hz _ d (fun c => by rw [w742224, hl])
        (by rw [w372669 a X hDz]; exact y.w919951 0) ((hM.par β).1.1 y hy)
    rw [← neg_sub, neg_div, w720259 M X a β (hD β)]
    apply y.w621548 k.w482450.w633397
    split_ifs with hn
    · obtain ⟨c, -, hinv⟩ := w270564 hM hn
      have hq : y.v494659 0 (M.par (S.w224517 β)) := (hM.par (S.w224517 β)).1.1 y (M.w506214.2 hy)
      rw [div_eq_mul_inv, hinv]
      simpa only [add_zero] using
        y.w058150 k.w482450.w633397 hk (y.w058150 k.w482450.w633397 hq (y.w133803 k.w482450.w041664 c))
    · rwa [div_one]
  · intro o ho
    have w238492 := hD β
    have w618899 : ∀ (δ : Derivation ℤ F F) (e : Derivation ℤ Ω Ω),
        (∀ c, δ (algebraMap Ω F c) = algebraMap Ω F (e c)) →
        (∀ x, M.Over x β → x.v494659 0 (δ (M.par β))) → ∀ x, M.Over x β → x.v494659 0 (δ o) := by
      intro δ e he h x hx
      refine w274511 k.w482450 x (w748068 k hB X b hM β hx) δ e he ?_ (ho.1 x hx)
      rw [map_sub, he]
      exact x.w305260 k.w482450.w633397 k.w482450.w252861 (h x hx) (x.w133803 k.w482450.w041664 _)
    have hg : w578634 X (M.gen X β) (M.par β) = if β ∈ S.v259673 then M.par β else 1 := by
      rw [w593970, w289150.gen, div_mul_cancel₀ _ w238492]
    rw [← w921992, ← w593970]
    refine ⟨⟨w618899 _ d (fun c => by rw [w742224, hl])
        (fun x _ => by rw [w372669 a X w238492]; exact x.w919951 0),
      w457927 k hB X b hM β _ (w800729 _) (by rw [w372669 a X w238492, map_zero]; exact zero_le_one)
        (fun _ => by rw [w372669 a X w238492, map_zero]; exact zero_le) ho⟩,
      ⟨w618899 _ 0 (fun c => by rw [w715518]; simp) (fun x hx => ?_),
      w457927 k hB X b hM β _ (w789970 _) ?_ (fun hn => by rw [hg]; simp [hn]) ho⟩⟩
    · rw [hg]
      split_ifs
      · exact (hM.par β).1.1 x hx
      · simpa using x.w133803 k.w482450.w041664 (1 : Ω)
    · rw [hg]
      split_ifs
      · exact (hM.par β).1.2.1
      · simp

end w439130.w893729.v024315
