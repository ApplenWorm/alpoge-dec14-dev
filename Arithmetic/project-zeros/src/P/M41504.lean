module

public import P.M80458
public import P.M03134
public import P.M86660
public import P.M37888
public import P.M74183

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w192360.w798341
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.w541013

theorem w582340 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ν : Type} (D : ν → Prop)
    [DecidablePred D] (y : ν → X) (l : List ν) :
    (l.map fun i => (if D i then (1 : ℝ≥0) else 0) • y i).foldr (· ⊞₂ ·) 0 =
      ((l.filter fun i => decide (D i)).map y).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : D i
    · rw [List.map_cons, List.foldr_cons, List.filter_cons_of_pos (by simpa using hi), List.map_cons,
        List.foldr_cons, if_pos hi, one_smul, ih]
    · rw [List.map_cons, List.foldr_cons, List.filter_cons_of_neg (by simpa using hi), if_neg hi,
        w903466.v720974, w903466.w305512, ih]

theorem w222303 {ν : Type} [DecidableEq ν] {l m : List ν} (hl : l.Nodup) (hm : m <:+ l) :
    (l.filter fun i => decide (i ∈ m)) = m := by
  obtain ⟨pre, rfl⟩ := hm
  have hd := List.disjoint_of_nodup_append hl
  rw [List.filter_append, List.filter_eq_nil_iff.2 (fun a ha => by simpa using fun h' => hd ha h'),
    List.filter_eq_self.2 (fun a ha => by simpa using ha), List.nil_append]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w467367 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → w354910 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.w323743 m (a i) (q i)) →
      E.w295295 X → ∀ (i : ν) (l : List ν), (i :: l) <:+ (Finset.univ : Finset ν).toList →
      (E.ℛ.w293067 (a i) (q i) (X i), E.ℛ.w293067 (a i) (q i) (X i)) ∈ w156205 E.ℛ E.g ∧
      E.v970510 ((l.map fun j => E.ℛ.w293067 (a j) (q j) (X j)).foldr (· ⊞₂ ·) 0) ∧
      w355524 E.w.toExt {E.ℛ.w293067 (a i) (q i) (X i)} {(l.map fun j => E.ℛ.w293067 (a j) (q j) (X j)).foldr (· ⊞₂ ·) 0} ∧
      w530770 (E.ℛ.w293067 (a i) (q i) (X i)) ((l.map fun j => E.ℛ.w293067 (a j) (q j) (X j)).foldr (· ⊞₂ ·) 0) = 0 := by
  intro κ
  obtain ⟨c, hc⟩ := w033484 (L := L) κ
  refine ⟨c, fun E hE ν _ _ m a q _ X hcard w604799 w513829 i l w479733 => ?_⟩
  set y : ν → E.w.W.M.F := fun j => E.ℛ.w293067 (a j) (q j) (X j) with hy
  have hU : ∀ j, w369767 (X j) := (w834876 (E := X)).1 w513829 |>.1
  have w123776 : ∀ j, w733139 E.w E.sc E.w229224 E.B m (a j) := fun j =>
    ⟨(w604799 j).1, (w604799 j).2.1, E.g, E.w654594, E.w989337, (w604799 j).2.2.2.1⟩
  have hfix : ∀ j, v050344 (X j) (y j) := fun j => E.ℛ.fix (X j) (w123776 j) (w604799 j).2.2.2.2 (hU j)
  have w622330 : (i :: l).Nodup := (Finset.nodup_toList _).sublist w479733.sublist
  have w425870 : i ∉ l := (List.nodup_cons.1 w622330).1
  have hl : l <:+ (Finset.univ : Finset ν).toList := (List.suffix_cons i l).trans w479733
  have w424023 : (l.map y).foldr (· ⊞₂ ·) 0 = w381257 Finset.univ fun j => (if j ∈ l then (1 : ℝ≥0) else 0) • y j := by
    unfold w381257
    refine Eq.symm ((w582340 (fun j => j ∈ l) y _).trans ?_)
    beta_reduce
    rw [w222303 (Finset.nodup_toList _) hl]
  have w076856 : ∀ f : Empty → E.w.W.M.F, w381257 Finset.univ f = 0 := fun f => by
    simp [w381257]
  have ht := hc E hE (μ := Empty) m a q X (fun _ => Unit) (fun j => j.elim)
    (fun j => if j ∈ l then 1 else 0) (fun _ => 0) hcard
    (by simpa using pow_nonneg (by linarith [E.w472339] : (0 : ℝ) ≤ E.Z) κ) w604799 hU (fun j => j.elim)
    (fun j => j.elim) (fun j => by split_ifs <;> simp) (fun j => j.elim)
  rw [w076856, w360789, ← w424023] at ht
  let T' : w131897 → ∀ z : {z // z ≠ i}, w778835 E.w.D (q z.1) := fun ω z => X z.1 ω
  have w254772 : w369767 (v908891 (X i) T') :=
    w063112.w523873 w513829 (Equiv.piSplitAt i (fun z => w778835 E.w.D (q z)))
  have w915585 : ∀ l' : List ν, (∀ j ∈ l', j ≠ i) → v050344 T' ((l'.map y).foldr (· ⊞₂ ·) 0) := by
    intro l' hl'
    induction l' with
    | nil => exact (w140289 T').1.zero
    | cons j l' ih =>
      have hj : j ≠ i := hl' j (by simp)
      exact (w140289 T').1.box _ (v050344.mono (hfix j) (fun ω ω' h => congrFun h ⟨j, hj⟩)) _
        (ih fun k hk => hl' k (by simp [hk]))
  have hap : w355524 E.w.toExt {y i} {(l.map y).foldr (· ⊞₂ ·) 0} :=
    w379801.w640158 w254772 (fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact hfix i)
      (fun z hz => by
        rw [Set.mem_singleton_iff.1 hz]
        exact w915585 l fun j hj hji => w425870 (hji ▸ hj))
  refine ⟨⟨m, q i, inferInstance, a i, a i, X i, (w604799 i).1, (w604799 i).2.1, (w604799 i).2.2.2.1, (w604799 i).2.2.2.1,
    (w604799 i).2.2.2.2, hU i, rfl⟩, ht, hap, ?_⟩
  obtain ⟨g, I, I', hd, hA, hB⟩ := hap
  have h1 := w379801.w052195.w706410 (h := E.w.toExt) hd (g • y i)
    ⟨(E.ℛ.w252960 (X i) (w123776 i) (w604799 i).2.2.2.2 (hU i)).g g, hA _ (Set.mem_singleton _)⟩
    (g • (l.map y).foldr (· ⊞₂ ·) 0) (hB _ (Set.mem_singleton _))
  rwa [w446982] at h1

end w920300.w192360.w798341

namespace w920300.w192360
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w909278 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → w354910 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.w323743 m (a i) (q i)) →
      E.w295295 X →
      dist (E.S.v040221 (E.w158919 a q X)) (w381257 Finset.univ fun i => E.v153280 (a i) (q i) (X i)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := w798341.w467367 (L := L) κ
  refine ⟨max c₁ (2 * (κ + k + 1)), fun E hE ν _ _ m a q _ X hcard w604799 w513829 => ?_⟩
  have w371426 : E.v364617 c₁ := hE.mono (le_max_left _ _)
  obtain ⟨-, hZT, w441976⟩ := hE
  set y : ν → E.w.W.M.F := fun j => E.ℛ.w293067 (a j) (q j) (X j) with hy
  set e : ℝ := 2 * (E.Z ^ (κ + k + 1))⁻¹ with he
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w404670 : (0 : ℝ) < E.sc.T := by linarith
  have he0 : 0 ≤ e := by positivity
  have w424931 : 2 * (E.γ + E.sc.T * (E.sc.T ^ 2)⁻¹) ≤ e ^ 2 := by
    have hc0 : max c₁ (2 * (κ + k + 1)) ≠ 0 := by
      have := le_max_right c₁ (2 * (κ + k + 1)); omega
    have hγ : E.γ ≤ E.sc.T⁻¹ := w441976.trans (inv_anti₀ w404670 (le_self_pow₀ w857782 hc0))
    have w658307 : E.Z ^ ((κ + k + 1) * 2) ≤ E.sc.T := by
      refine le_trans (pow_le_pow_right₀ w081952 ?_) hZT
      have := le_max_right c₁ (2 * (κ + k + 1)); omega
    have w414016 : E.sc.T * (E.sc.T ^ 2)⁻¹ = E.sc.T⁻¹ := by
      rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ w404670.ne', one_mul]
    have hTi : E.sc.T⁻¹ ≤ (E.Z ^ ((κ + k + 1) * 2))⁻¹ := inv_anti₀ (by positivity) w658307
    rw [w414016, he, mul_pow, inv_pow, ← pow_mul]
    linarith
  have key : ∀ l : List ν, l <:+ (Finset.univ : Finset ν).toList →
      dist (E.S.v040221 ((l.map y).foldr (· ⊞₂ ·) 0)) ((l.map fun j => E.S.v040221 (y j)).foldr (· ⊞₂ ·) 0) ≤
        l.length * e := by
    intro l hl
    induction l with
    | nil =>
      have h0 := w379801.w704844.w659298 E.S 0
      simp only [List.map_nil, List.foldr_nil, List.length_nil, CharP.cast_eq_zero, zero_mul]
      unfold w225675 at h0
      rw [h0, dist_self]
    | cons i l ih =>
      obtain ⟨w286148, w985800, hap, hip⟩ := hc₁ E w371426 m a q X hcard w604799 w513829 i l hl
      have ih' := ih ((List.suffix_cons i l).trans hl)
      set S := (l.map y).foldr (· ⊞₂ ·) 0 with hS
      set R := (l.map fun j => E.S.v040221 (y j)).foldr (· ⊞₂ ·) 0 with hR
      have w118788 : w530770 (E.S.v040221 (y i)) (E.S.v040221 S) ≤ E.γ + E.sc.T * (E.sc.T ^ 2)⁻¹ :=
        E.indep.w775305 (y i) (y i) w286148 S w985800.1 hap ((E.sc.T ^ 2)⁻¹) (by positivity) w985800.2
      have hsq := w379801.w704844.w224839 E.S (y i) S
      rw [hip, sub_zero] at hsq
      have w110546 : dist (E.S.v040221 (y i ⊞₂ S)) (E.S.v040221 (y i) ⊞₂ E.S.v040221 S) ≤ e :=
        (pow_le_pow_iff_left₀ dist_nonneg he0 two_ne_zero).1 (by linarith)
      have w469865 := w933315 (E.S.v040221 (y i)) (E.S.v040221 S) (E.S.v040221 (y i)) R
      rw [dist_self, zero_add] at w469865
      show dist (E.S.v040221 (y i ⊞₂ S)) (E.S.v040221 (y i) ⊞₂ R) ≤ ((i :: l).length : ℝ) * e
      calc dist (E.S.v040221 (y i ⊞₂ S)) (E.S.v040221 (y i) ⊞₂ R)
          ≤ dist (E.S.v040221 (y i ⊞₂ S)) (E.S.v040221 (y i) ⊞₂ E.S.v040221 S) +
            dist (E.S.v040221 (y i) ⊞₂ E.S.v040221 S) (E.S.v040221 (y i) ⊞₂ R) := dist_triangle _ _ _
        _ ≤ e + l.length * e := by linarith
        _ = ((i :: l).length : ℝ) * e := by rw [List.length_cons]; push_cast; ring
  have hfin := key _ List.suffix_rfl
  have hlen : ((Finset.univ : Finset ν).toList.length : ℝ) = Fintype.card ν := by
    rw [Finset.length_toList, Finset.card_univ]
  rw [hlen] at hfin
  refine hfin.trans ?_
  have w806963 : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := by positivity
  have h2 : 2 * E.Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one w019127]; linarith [E.w472339]
  calc (Fintype.card ν : ℝ) * e ≤ E.Z ^ κ * e := mul_le_mul_of_nonneg_right hcard he0
    _ = (E.Z ^ k)⁻¹ * (2 * E.Z⁻¹) := by
        rw [he, show κ + k + 1 = κ + k + 1 from rfl, pow_succ, pow_add]
        field_simp
    _ ≤ (E.Z ^ k)⁻¹ := by nlinarith

theorem w166078 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → w354910 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, w131897 → w778835 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.w323743 m (a i) (q i)) →
      E.w295295 X → ∀ n : E.S.X, E.S.w907786 n = 0 → dist n v887503.o ≤ E.A * E.sc.T →
        ∑ i, E.S.b (E.ℛ.w293067 (a i) (q i) (X i)) n - E.A * (E.Z ^ k)⁻¹ ≤ E.S.b (E.w158919 a q X) n := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := w798341.w467367 (L := L) κ
  refine ⟨max c₁ (κ + k + 1), fun E hE ν _ _ m a q _ X hcard w604799 w513829 n hn hno => ?_⟩
  have w371426 : E.v364617 c₁ := hE.mono (le_max_left _ _)
  obtain ⟨-, hZT, w441976⟩ := hE
  set y : ν → E.w.W.M.F := fun j => E.ℛ.w293067 (a j) (q j) (X j) with hy
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have key : ∀ l : List ν, l <:+ (Finset.univ : Finset ν).toList →
      (l.map fun j => E.S.b (y j) n).sum - l.length * ((E.A : ℝ) * E.γ) ≤
        E.S.b ((l.map y).foldr (· ⊞₂ ·) 0) n := by
    intro l hl
    induction l with
    | nil =>
      have h0 := E.S.v485645.w110835 0 0 (0 : E.w.W.M.F) n
      rw [w903466.v171606, w560912.w352774, NNReal.coe_zero, zero_mul] at h0
      simp only [List.map_nil, List.sum_nil, List.length_nil, CharP.cast_eq_zero, zero_mul, sub_zero,
        List.foldr_nil]
      exact h0.ge
    | cons i l ih =>
      obtain ⟨w286148, w985800, hap, -⟩ := hc₁ E w371426 m a q X hcard w604799 w513829 i l hl
      have ih' := ih ((List.suffix_cons i l).trans hl)
      have hsup : E.S.b (y i) n + E.S.b ((l.map y).foldr (· ⊞₂ ·) 0) n - (E.A : ℝ) * E.γ ≤
          E.S.b (y i ⊞₂ (l.map y).foldr (· ⊞₂ ·) 0) n :=
        E.indep.sup (y i) (y i) w286148 _ w985800.1 hap n hn hno
      simp only [List.map_cons, List.sum_cons, List.foldr_cons, List.length_cons]
      push_cast
      linarith
  have hfin := key _ List.suffix_rfl
  have hlen : ((Finset.univ : Finset ν).toList.length : ℝ) = Fintype.card ν := by
    rw [Finset.length_toList, Finset.card_univ]
  have hsum : ((Finset.univ : Finset ν).toList.map fun j => E.S.b (y j) n).sum = ∑ i, E.S.b (y i) n :=
    Finset.sum_map_toList _ _
  rw [hlen, hsum] at hfin
  have hγ : E.γ ≤ (E.Z ^ (κ + k))⁻¹ := by
    refine w441976.trans (inv_anti₀ (by positivity) ?_)
    calc E.Z ^ (κ + k) ≤ E.Z ^ max c₁ (κ + k + 1) :=
          pow_le_pow_right₀ w081952 (by have := le_max_right c₁ (κ + k + 1); omega)
      _ ≤ E.sc.T := hZT
      _ ≤ E.sc.T ^ max c₁ (κ + k + 1) :=
          le_self_pow₀ w857782 (by have := le_max_right c₁ (κ + k + 1); omega)
  have hcg : (Fintype.card ν : ℝ) * E.γ ≤ (E.Z ^ k)⁻¹ := by
    calc (Fintype.card ν : ℝ) * E.γ ≤ E.Z ^ κ * (E.Z ^ (κ + k))⁻¹ :=
          mul_le_mul hcard hγ E.w104467.le (by positivity)
      _ = (E.Z ^ k)⁻¹ := by rw [pow_add]; field_simp
  have w671926 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have w032394 : (Fintype.card ν : ℝ) * ((E.A : ℝ) * E.γ) ≤ E.A * (E.Z ^ k)⁻¹ := by
    calc (Fintype.card ν : ℝ) * ((E.A : ℝ) * E.γ) = E.A * ((Fintype.card ν : ℝ) * E.γ) := by ring
      _ ≤ E.A * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left hcg w671926
  refine le_trans ?_ hfin
  linarith

end w920300.w192360

end
