module
public import P.M25131
public import P.M02695
public import P.M58216
public import P.M54693
public import P.M52913
public import P.M52947
public import P.M07785

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961 w357961.w904492
namespace w062167
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w251852 {D : Type} [Fintype D] (ω : Module.Basis D ℤ (𝓞 L)) {m n : Type} (u : ℤ)
    (t : Matrix m n (𝓞 L)) : v675756 ω ((u : 𝓞 L) • t) = u • v675756 ω t := by
  ext p q
  simp only [v675756, Matrix.smul_apply, smul_eq_mul]
  rw [mul_assoc, ← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

omit [NumberField L] [IsGalois ℚ L] in
theorem w973527 (Q : ℕ) (n : ℕ) :
    toF (w904492.w781849 ((Q : 𝓞 L), (1 : 𝓞 L)) n) = w904492.w781849 ((Q : L), (1 : L)) n := by
  ext u i
  simp [toF, w904492.w781849]

omit [NumberField L] [IsGalois ℚ L] in
theorem w508504 (α β : 𝓞 L) (n : ℕ) :
    toF (w904492.w271316 α β n) = w904492.w271316 (algebraMap (𝓞 L) L α) (algebraMap (𝓞 L) L β) n := by
  ext i j
  simp only [toF, w904492.w271316, Matrix.map_apply]
  split_ifs <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem w276339 (α β : ℤ) (n : ℕ) :
    (tov129527 (w904492.w271316 α β n) : Matrix _ _ (𝓞 L)) = w904492.w271316 (α : 𝓞 L) (β : 𝓞 L) n := by
  ext i j
  simp only [tov129527, w904492.w271316, Matrix.map_apply]
  split_ifs <;> simp

omit [NumberField L] [IsGalois ℚ L] in
theorem w185599 (Q v : ℕ) (n : ℕ) :
    w904492.w271316 (1 : 𝓞 L) (-(Q : 𝓞 L)) n =
      w904492.w271316 (1 : 𝓞 L) (v : 𝓞 L) n + ((-((Q : ℤ) + (v : ℤ)) : ℤ) : 𝓞 L) • w904492.w271316 (0 : 𝓞 L) 1 n := by
  ext i j
  simp only [w904492.w271316, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem w725353 {h : v166225 L} {k : ℕ} (E : h.w555175 k) (hg : ∀ v, E.w858857 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) (v : Fin k) :
    E.tov999155.g v 0 0 = 1 ∧ E.tov999155.g v 0 1 = ((v : ℕ) : L) ∧ E.tov999155.g v 1 0 = 0 ∧ E.tov999155.g v 1 1 = 1 := by
  rw [E.cast v, hg v]
  simp [toF]

theorem w580244 {h : v166225 L} {k : ℕ} (E : h.w555175 k) (hg : ∀ v, E.w858857 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {c : L} (hc : c ≠ 0) : E.tov999155.w932892 (c * Q, c) := by
  refine ⟨fun h0 => hc (congrArg Prod.snd h0), fun v => ?_⟩
  obtain ⟨w783849, w254759, -, -⟩ := w725353 E hg v
  simp only [w904492.v999155.v957874, w783849, w254759]
  have w713276 : ((Q + (v : ℕ) : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  push_cast at w713276
  have : 1 * (c * (Q : L)) + ((v : ℕ) : L) * c = c * ((Q : L) + ((v : ℕ) : L)) := by ring
  rw [this]
  exact mul_ne_zero hc w713276

theorem w241447 {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ} (D : w904492.v999155 M k) (e : ℕ)
    {m m' : Multiset (Fin k)} (hm : m ≤ m') : w111032 D e m e ≤ w111032 D e m' e := by
  obtain ⟨w, rfl⟩ := Multiset.le_iff_exists_add.1 hm
  induction w using Multiset.induction_on with
  | empty => simp
  | cons a w ih =>
    rw [Multiset.add_cons]
    exact (ih (Multiset.le_add_right _ _)).trans (w294547 D (by omega) a)

theorem w206163 {h : v166225 L} {k : ℕ} (E : h.w555175 k) (hg : ∀ v, E.w858857 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he : e ≤ 2 * E.w492462 + 1) {m : Multiset (Fin k)} (hm : m ≤ w868658 E.tov999155) :
    (w111032 E.tov999155 e m e).map (w904492.w781849 ((Q : L), (1 : L)) e) =
      (E.w915440 e).map (w904492.w781849 ((Q : L), (1 : L)) e) := by
  have hoff : E.tov999155.w932892 ((Q : L), 1) := by simpa using w580244 E hg hQ (one_ne_zero : (1 : L) ≠ 0)
  have htop : (E.tov999155.w977455 e e).map (w904492.w781849 ((Q : L), (1 : L)) e) =
      (E.w915440 e).map (w904492.w781849 ((Q : L), (1 : L)) e) := by
    rw [← E.tov999155.w515711 e hoff.1, E.tov999155.w203641 e hoff]
  refine le_antisymm ?_ ?_
  · rw [← htop, ← w121484 E.tov999155 he]
    exact v747052.Sub.v146988 _ (w241447 E.tov999155 e hm)
  · have := w241447 E.tov999155 e (Multiset.zero_le m)
    rw [w892096] at this
    exact v747052.Sub.v146988 _ this


theorem w108469 {ι κ : Type} [Fintype ι] [Fintype κ] (X : Matrix κ ι (𝓞 L)) (S : h.W.M.Sub ι) :
    v746865.w373349 (v675756 h.ω X) (h.e ι S) = h.e κ (S.map (toF X)) := by
  change v747052.Sub.map (w837720 ℚ (v675756 h.ω X)) (h.e ι S) = _
  rw [show w837720 ℚ (v675756 h.ω X) = v675756 h.b (toF X) from (w671212 h.ω h.b h.b_eq X).symm, h.e_map]

theorem w422223 {k : ℕ} (E : h.w555175 k) (hg : ∀ v, E.w858857 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {d : ℕ} (hd : d + 1 ≤ 2 * E.w492462 + 1) (ℓ : Nat.Primes) (v : Fin k)
    (m : Multiset (Fin k)) (hm : v ::ₘ m ≤ w868658 E.tov999155) :
    h.A.w546686 ℓ (v675756 h.ω (w904492.w781849 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
        (h.e _ (w111032 E.tov999155 (d + 1) (v ::ₘ m) (d + 1))) +
      (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) *
        ENNReal.ofReal (w322504.w553964 (h.e _ (w111032 E.tov999155 (d + 1) (v ::ₘ m) (d + 1))) -
          w322504.w553964 (h.e _ (w111032 E.tov999155 (d + 1) m (d + 1)))) ≤
    h.A.w546686 ℓ (v675756 h.ω (w904492.w781849 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
        (h.e _ (w111032 E.tov999155 (d + 1) m (d + 1))) := by
  classical
  have hcard : d + 1 ≤ d + Multiset.card (v ::ₘ m) := by rw [Multiset.card_cons]; omega
  obtain ⟨w783849, w254759, w754179, w206190⟩ := w725353 E hg v
  obtain ⟨s0, hs0⟩ := w668174.w143628 (isCoprime_one_left : IsCoprime (1 : ℤ) (-(Q : ℤ))) d
  have hu : (Q : ℤ) + ((v : ℕ) : ℤ) ≠ 0 := by omega
  have hX : v675756 h.ω (w904492.w271316 (1 : 𝓞 L) ((v : ℕ) : 𝓞 L) d) -
      ((Q : ℤ) + ((v : ℕ) : ℤ)) • v675756 h.ω (w904492.w271316 (0 : 𝓞 L) 1 d) =
      v675756 h.ω (w904492.w271316 (1 : 𝓞 L) (-(Q : 𝓞 L)) d) := by
    rw [w185599 Q v d, w282934, w251852, neg_smul, ← sub_eq_add_neg]
  refine w472536.w531564 ℓ _ (v675756 h.ω (w904492.w271316 (1 : 𝓞 L) ((v : ℕ) : 𝓞 L) d))
    (v675756 h.ω (w904492.w271316 (0 : 𝓞 L) 1 d)) _ hu (v675756 h.ω (tov129527 s0)) ?_
    (h.e _ (w111032 E.tov999155 (d + 1) (v ::ₘ m) d)) ?_ ?_ ?_ ?_ ?_
  ·
    have hO : w904492.w271316 (1 : 𝓞 L) (-(Q : 𝓞 L)) d = tov129527 (w904492.w271316 (1 : ℤ) (-(Q : ℤ)) d) := by
      rw [w276339]; simp
    rw [hX, ← w919850, hO, ← Matrix.map_mul, hs0, Matrix.map_one _ (map_zero _) (map_one _), w487452]
  · exact OrderHomClass.mono (h.e _) (w294547 E.tov999155 (by omega) v)
  · rw [w108469, w108469, w973527, w206163 E hg hQ hd ((Multiset.le_cons_self m v).trans hm),
      w206163 E hg hQ hd hm]
  · rw [hX, w108469, w508504]
    simp only [map_one, map_neg, map_natCast]
    change h.e _ (w111032 E.tov999155 (d + 1) (v ::ₘ m) (d + 1)) ⊓
      v747052.Sub.v663963 (w837720 ℚ (v675756 h.ω (w904492.w781849 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))) ⊥ = _
    rw [show w837720 ℚ (v675756 h.ω (w904492.w781849 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) =
        v675756 h.b (toF (w904492.w781849 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) from (w671212 h.ω h.b h.b_eq _).symm,
      w973527]
    have hb : v747052.Sub.v663963 (v675756 h.b (w904492.w781849 ((Q : L), (1 : L)) (d + 1))) (⊥ : h.A.M.Sub (Unit × h.D)) =
        h.e _ (v747052.Sub.v663963 (w904492.w781849 ((Q : L), (1 : L)) (d + 1)) ⊥) := by
      rw [h.w578560, map_bot]
    rw [hb, ← map_inf]
    congr 1
    have w689870 : E.tov999155.w932892 (-(Q : L), -(1 : L)) := by
      simpa using w580244 E hg hQ (neg_ne_zero.2 one_ne_zero : (-1 : L) ≠ 0)
    have hBc := w238291 E.tov999155 (α := (1 : L)) (β := -(Q : L)) w689870 hcard
    rw [w599708 (by simp : ((Q : L), (1 : L)) ≠ 0) d]
    dsimp only
    rw [← hBc, v747052.Sub.v116500, inf_comm]
  · rw [w108469, w508504]
    apply OrderHomClass.mono (h.e _)
    simp only [map_one, map_natCast]
    rw [w839415 E.tov999155 (d + 1) v m d, w783849, w254759]
    exact v747052.Sub.v142627 _ _
  · rw [w108469, w508504]
    apply OrderHomClass.mono (h.e _)
    simp only [map_zero, map_one]
    exact w493559 E.tov999155 hcard 0 1


theorem w374265 {k : ℕ} (E : h.w555175 k) (hg : ∀ v, E.w858857 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {d : ℕ} (hd : d + 1 ≤ 2 * E.w492462 + 1) (m : Multiset (Fin k))
    (hm : m ≤ w868658 E.tov999155) :
    ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧
      ∑ v, c v = w322504.w553964 (h.e _ (w111032 E.tov999155 (d + 1) m (d + 1))) - w322504.w553964 (h.e _ (E.w915440 (d + 1))) ∧
      ∀ ℓ : Nat.Primes, h.A.w546686 ℓ (v675756 h.ω (w904492.w781849 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
          (h.e _ (w111032 E.tov999155 (d + 1) m (d + 1))) +
          ENNReal.ofReal (∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v) ≤
        h.A.w546686 ℓ (v675756 h.ω (w904492.w781849 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) (h.e _ (E.w915440 (d + 1))) := by
  classical
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨0, fun _ => le_rfl, ?_, fun ℓ => ?_⟩
    · simp [w892096]
    · simp [w892096]
  | cons v m ih =>
    obtain ⟨c, hc0, hcs, hτ⟩ := ih ((Multiset.le_cons_self m v).trans hm)
    have w254759 := OrderHomClass.mono (h.e (Fin (d + 1)))
      (w294547 E.tov999155 (e := d + 1) (N := d + 1) (m := m) (by omega) v)
    set Δ : ℝ := w322504.w553964 (h.e _ (w111032 E.tov999155 (d + 1) (v ::ₘ m) (d + 1))) -
      w322504.w553964 (h.e _ (w111032 E.tov999155 (d + 1) m (d + 1))) with hΔ
    have w647932 : 0 ≤ Δ := by rw [hΔ]; linarith [w322504.w168669 w254759]
    refine ⟨fun w => c w + if w = v then Δ else 0, fun w => ?_, ?_, fun ℓ => ?_⟩
    · show 0 ≤ c w + (if w = v then Δ else 0)
      split_ifs <;> linarith [hc0 w]
    · rw [Finset.sum_add_distrib, hcs, Finset.sum_ite_eq' Finset.univ v,
        if_pos (Finset.mem_univ v), hΔ]
      ring
    · have w424931 := w422223 h E hg hQ hd ℓ v m hm
      have hsum : ∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * (c w + if w = v then Δ else 0) =
          (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Δ +
            ∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w := by
        simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq' Finset.univ v,
          Finset.mem_univ, if_true]
        ring
      rw [hsum]
      have hq : ENNReal.ofReal ((padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Δ) =
          (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      calc _ ≤ h.A.w546686 ℓ (v675756 h.ω (w904492.w781849 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (w111032 E.tov999155 (d + 1) (v ::ₘ m) (d + 1))) +
            ((padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w)) := by
            rw [← hq]; exact add_le_add le_rfl ENNReal.ofReal_add_le
        _ = (h.A.w546686 ℓ (v675756 h.ω (w904492.w781849 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (w111032 E.tov999155 (d + 1) (v ::ₘ m) (d + 1))) +
            (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ≥0∞) * ENNReal.ofReal Δ) +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w) := by
            rw [add_assoc]
        _ ≤ h.A.w546686 ℓ (v675756 h.ω (w904492.w781849 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
              (h.e _ (w111032 E.tov999155 (d + 1) m (d + 1))) +
              ENNReal.ofReal (∑ w : Fin k, (padicValInt ℓ ((Q : ℤ) + ((w : ℕ) : ℤ)) : ℝ) * c w) :=
            add_le_add w424931 le_rfl
        _ ≤ _ := hτ ℓ


theorem w745735 {k : ℕ} (E : h.w555175 k) (hg : ∀ v, E.w858857 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1])
    {Q : ℕ} (hQ : 1 ≤ Q) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.w492462) :
    Real.log Q * (w322504.w553964 (E.tov999155.w977455 e e) - w322504.w553964 (E.w915440 e)) ≤
      h.A.v918804 (v675756 h.ω (w904492.w781849 ((Q : 𝓞 L), (1 : 𝓞 L)) e)) (h.e (Fin e) (E.w915440 e)) / Fintype.card h.D := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  have hd : d + 1 ≤ 2 * E.w492462 + 1 := by omega
  obtain ⟨c, hc0, hcs, hτ⟩ := w374265 h E hg hQ hd (w868658 E.tov999155) le_rfl
  rw [w121484 E.tov999155 hd, h.w878645, h.w878645] at hcs
  rw [w121484 E.tov999155 hd] at hτ
  have w293587 : h.W.v968609 (E.w915440 (d + 1)) := by
    unfold w904492.v999155.w915440
    exact w904492.w327440.w259242 fun v =>
      v747052.v968609.map _ (w904492.w689281.w739496 fun _ => (E.fin v).2 _)
  have hw : h.A.v968609 (h.e _ (E.w915440 (d + 1))) := h.w918207 _ w293587
  have hE := h.deg.summable (v675756 h.ω (w904492.w781849 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) _ hw
  have h1 : ∀ ℓ : Nat.Primes, ∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v ≤
      h.A.w884184 ℓ (v675756 h.ω (w904492.w781849 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1))) (h.e _ (E.w915440 (d + 1))) := fun ℓ => by
    rw [v746865.w868590]
    exact (ENNReal.ofReal_le_iff_le_toReal (v746865.w892656 ℓ hE)).1 (le_trans le_add_self (hτ ℓ))
  have hu : ∀ v : Fin k, (Q : ℤ) + ((v : ℕ) : ℤ) ≠ 0 := fun v => by omega
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v : Fin k =>
    (w668174.w938316 (hu v)).toFinset with hs
  have w463900 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v : Fin k, Real.log Q ≤ ∑ ℓ ∈ s, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Real.log ℓ := by
    intro v
    rw [w668174.w534353 (s := s) (u := (Q : ℤ) + ((v : ℕ) : ℤ)) (fun ℓ hℓ => by
      rw [hs, Finset.mem_biUnion]
      exact ⟨v, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hℓ⟩)]
    apply Real.log_le_log (by exact_mod_cast hQ)
    push_cast
    rw [abs_of_nonneg (by positivity)]
    linarith [(Nat.cast_nonneg (v : ℕ) : (0 : ℝ) ≤ (v : ℕ))]
  have h3 : ∑ ℓ ∈ s, Real.log ℓ * h.A.w884184 ℓ (v675756 h.ω (w904492.w781849 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
      (h.e _ (E.w915440 (d + 1))) ≤ h.A.v918804 (v675756 h.ω (w904492.w781849 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
      (h.e _ (E.w915440 (d + 1))) :=
    Summable.sum_le_tsum s (fun ℓ _ => mul_nonneg (w463900 ℓ) (by rw [v746865.w868590]; exact ENNReal.toReal_nonneg))
      (v746865.w337974 hE)
  have hcard : (0 : ℝ) < Fintype.card h.D := by
    haveI : Nonempty h.D := h.ω.index_nonempty
    exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hcard]
  calc Real.log Q * (w322504.w553964 (E.tov999155.w977455 (d + 1) (d + 1)) - w322504.w553964 (E.w915440 (d + 1))) * Fintype.card h.D
      = ∑ v, c v * Real.log Q := by rw [← Finset.sum_mul, hcs]; ring
    _ ≤ ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * Real.log ℓ :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h2 v) (hc0 v)
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v : Fin k, (padicValInt ℓ ((Q : ℤ) + ((v : ℕ) : ℤ)) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * h.A.w884184 ℓ (v675756 h.ω (w904492.w781849 ((Q : 𝓞 L), (1 : 𝓞 L)) (d + 1)))
          (h.e _ (E.w915440 (d + 1))) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) (w463900 ℓ)
    _ ≤ _ := h3

end w062167
end w883580.Field

