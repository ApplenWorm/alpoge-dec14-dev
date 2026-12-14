module
public import P.M07030
public import P.M38186
public import P.M66401

@[expose] public section

noncomputable section
namespace w387988.w897473.w251721
open w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}


lemma w134475 {D : Derivation F K K} {a : K} (w838079 : D a ≠ 0) :
    Transcendental F a := by
  intro halg
  have hsep : (minpoly F a).Separable := (minpoly.irreducible halg.isIntegral).separable
  have h1 := hsep.aeval_derivative_ne_zero (minpoly.aeval F a)
  have h2 := D.map_aeval (minpoly F a) a
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h2
  exact (mul_ne_zero h1 w838079) h2.symm

lemma w986062 (hG : w767388 G) {i j : ℕ} (b : ℕ) (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  (w174552 G hG).2.2.2.1 i j b b hij le_rfl

lemma w901874 (hG : w767388 G) {i b x z : ℕ} (hx : x ≤ G^[i] b) (hz : z ≤ G^[i] b) :
    x + z ≤ G^[i + 1] b ∧ x * z ≤ G^[i + 1] b ∧ x ^ z ≤ G^[i + 1] b := by
  obtain ⟨h1, h2, h3, -⟩ := (w174552 G hG).2.2.2.2.1 i b x z hx hz
  exact ⟨h1, h2, h3⟩

lemma w526377 (hG : w767388 G) (b : ℕ) {x : ℕ} (hx : x ≤ 10 ^ 9) : x ≤ G^[3] b :=
  hx.trans ((w174552 G hG).2.2.2.2.2.1 b)

omit [NumberField F] in
lemma w419570 (Ψ : F[X][X]) (x z : F) :
    Ψ.evalEval x z = (Ψ.map (evalRingHom x)).eval z := by
  simp only [evalEval, eval_map]
  exact (Polynomial.hom_eval₂ Ψ (RingHom.id _) (evalRingHom x) (C z)).trans (by simp)

lemma w976927 {c : F[X]} (hc : c ≠ 0) {x : F} (hx : c.eval x = 0) {D : ℕ}
    {M : ℝ} (hD : c.natDegree ≤ D) (hM : ∀ i, ht (c.coeff i) ≤ M) : ht x ≤ (D + 1) * (1 + M) := by
  have h1 := w560716 hc hx
  have w646646 : 0 ≤ M := (w324144 _).trans (hM 0)
  have w463900 : Real.log (c.natDegree + 1) ≤ c.natDegree := by
    have := Real.log_le_sub_one_of_pos (x := (c.natDegree : ℝ) + 1) (by positivity); linarith
  have hsum : ∑ i ∈ Finset.range (c.natDegree + 1), ht (c.coeff i) ≤ (c.natDegree + 1) * M := by
    calc _ ≤ ∑ i ∈ Finset.range (c.natDegree + 1), M := Finset.sum_le_sum fun i _ => hM i
      _ = _ := by simp
  have hD' : (c.natDegree : ℝ) ≤ D := by exact_mod_cast hD
  nlinarith [mul_le_mul_of_nonneg_right hD' w646646]

lemma w777826 {q : F[X]} {D : ℕ} {h : ℝ} (hq : q.natDegree ≤ D)
    (hh : ∀ j, ht (q.coeff j) ≤ h) (h0 : 0 ≤ h) (x : F) :
    ht (q.eval x) ≤ 2 * (D + 1) ^ 3 * (1 + h + ht x) := by
  have hS := w677715 hq hh h0
  have h1 := w260125 hS x 0
  rw [evalEval_C, w106311.1] at h1
  have hx := w324144 x
  have w463900 : Real.log ((D : ℝ) + 1) ≤ D := by
    have := Real.log_le_sub_one_of_pos (x := (D : ℝ) + 1) (by positivity); linarith
  have e1 : (1 : ℝ) ≤ D + 1 := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
  have e2 : ((D : ℝ) + 1) ^ 2 ≤ (D + 1) ^ 3 := pow_le_pow_right₀ e1 (by norm_num)
  have w694113 : ((D : ℝ) + 1) ^ 2 * D ≤ (D + 1) ^ 3 := by nlinarith
  have w033666 : (D : ℝ) ≤ (D + 1) ^ 3 := by nlinarith
  have a1 : ((D : ℝ) + 1) ^ 2 * h ≤ (D + 1) ^ 3 * h := mul_le_mul_of_nonneg_right e2 h0
  have a2 : ((D : ℝ) + 1) ^ 2 * D * ht x ≤ (D + 1) ^ 3 * ht x := mul_le_mul_of_nonneg_right w694113 hx
  have a3 : 0 ≤ ((D : ℝ) + 1) ^ 3 * h := by positivity
  have w560602 : 0 ≤ ((D : ℝ) + 1) ^ 3 * ht x := by positivity
  nlinarith

lemma w595281 {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) (c : F) (hc : ht c ≤ H) :
    v208099 F t y g H (algebraMap F K c) := by
  refine ⟨C (C c), 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, ?_⟩
  · rw [coeff_C]; split_ifs <;> simp
  · rw [coeff_C]; split_ifs
    · rw [coeff_C]; split_ifs
      · exact hc
      · rw [w106311.1]; exact hH
    · rw [coeff_zero, w106311.1]; exact hH
  · rw [coeff_one]; split_ifs
    · rw [w106311.2]; exact hH
    · rw [w106311.1]; exact hH
  · simp

lemma w225493 (hV : w189488) {O : v566686 F K} {f : K} (hf : f ∈ O.1) (c : F) :
    v080867 O (f + algebraMap F K c) = v080867 O f + c := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  have w515693 : algebraMap F K c ∈ O.1 := O.2.1 c
  have := map_add φ ⟨f, hf⟩ ⟨_, w515693⟩
  rw [hφ, hφ, hφ, hc] at this
  exact this

omit [NumberField F] in
lemma w892311 {O : v566686 F K} {f : K} (hf : f ∉ O.1) : v080867 O f = 0 := by
  simp [v080867, hf]


lemma w348586 (hV : w189488) (hG : w767388 G) {P : F[X][X]} {t y : K} {g : ℕ} {H : ℝ}
    (hM : w887255 P t y) (hP : w027929 P g) (w550723 : v319926 P ≤ H) {D : Derivation F K K}
    {a b : K} (ha : v208099 F t y g H a) (hb : v208099 F t y g H b) (w838079 : D a ≠ 0) :
    {O : v566686 F K | G^[20] g * (1 + H + ht (v080867 O a)) < ht (v080867 O b)}.encard ≤ G^[20] g := by
  classical
  have hH : 0 ≤ H := (w189626 P 0 0).1.trans w550723
  have w592256 := w134475 w838079
  have ha0 : a ≠ 0 := fun h => w592256 (h ▸ isAlgebraic_zero)
  have w135205 : ∀ O : v566686 F K, v080867 O 0 = 0 := fun O => by
    simpa using ((hV F K).1 O).choose_spec.2.1 0
  have mono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => w986062 hG g h
  have w914767 : ∀ i, 0 ≤ ((G^[i] g : ℕ) : ℝ) := fun i => Nat.cast_nonneg _
  have w624511 : ∀ {x : ℕ}, x ≤ 10 ^ 9 → x ≤ G^[3] g := fun hx => w526377 hG g hx
  have w731638 : g ≤ G^[3] g := by simpa using mono (i := 0) (j := 3) (by norm_num)
  by_cases w055743 : b = 0
  · subst w055743
    refine (Set.encard_le_encard (t := ∅) fun O hO => ?_).trans (by simp)
    simp only [Set.mem_ofPred_eq, w135205, w106311.1] at hO
    have := w324144 (v080867 O a)
    exact absurd hO (not_lt.mpr (mul_nonneg (w914767 20) (by linarith)))
  obtain ⟨hfin, hrank⟩ := w887255.v327114 hM
  have hP0 : P ≠ 0 := fun h => by have := hM.natDegree_pos; simp [h] at this
  have w262404 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  obtain ⟨Ψ, w358223, w855228, w185948⟩ := w076773 hG hM hP w550723 ha w592256
  obtain ⟨i0, w802658⟩ : ∃ i, Ψ.coeff i ≠ 0 := by
    by_contra h; simp only [not_exists, ne_eq, not_not] at h; exact w358223 (Polynomial.ext fun n => by simp [h n])
  set w033410 := G^[3] g with w453659
  set w930921 := G^[6] g with w312752
  set S := (Ψ.coeff i0).roots.toFinset with hS
  set w725258 : Set (v566686 F K) := {O | v080867 O b = 0 ∨
    w930921 * (1 + H + ht (v080867 O t) + ht (v080867 O y)) < ht (v080867 O b)} with w148147
  set w920358 : Set (v566686 F K) := {O | v080867 O a = 0 ∨
    w930921 * (1 + H + ht (v080867 O t) + ht (v080867 O y)) < ht (v080867 O a)} with w660618
  set Ti : Set (v566686 F K) := {O | t ∉ O.1} with hTi
  set w205746 : Set (v566686 F K) := {O | P.leadingCoeff.eval (v080867 O t) = 0} with w274997
  set w065886 : F → Set (v566686 F K) := fun c => {O | v080867 O (a + algebraMap F K (-c)) = 0} with hZc
  have hsub : {O : v566686 F K | G^[20] g * (1 + H + ht (v080867 O a)) < ht (v080867 O b)} ⊆
      w725258 ∪ w920358 ∪ Ti ∪ w205746 ∪ ⋃ c ∈ S, w065886 c := by
    intro O hO
    simp only [Set.mem_ofPred_eq] at hO
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    obtain ⟨⟨⟨⟨w394611, w866004⟩, w382930⟩, w724483⟩, w683070⟩ := hn
    simp only [w148147, w660618, hTi, w274997, Set.mem_ofPred_eq, not_or, not_lt, not_not] at w394611 w866004 w382930 w724483
    have w598112 := w642294 hV hM w382930 w724483
    have w278159 : a ∈ O.1 := by
      by_contra h; exact w866004.1 (w892311 h)
    have hψ : (Ψ.coeff i0).eval (v080867 O a) ≠ 0 := by
      intro h0; apply w683070; rw [Set.mem_iUnion₂]
      refine ⟨v080867 O a, ?_, ?_⟩
      · rw [hS, Multiset.mem_toFinset, mem_roots w802658]; exact h0
      · show v080867 O (a + algebraMap F K (-(v080867 O a))) = 0
        rw [w225493 hV w278159]; ring
    have hrel := (w966050 hV w278159 w382930 Ψ).2
    rw [w185948, w135205] at hrel
    have hc0 : Ψ.map (evalRingHom (v080867 O a)) ≠ 0 := fun h => hψ (by
      have := congrArg (fun p => coeff p i0) h; simpa [coeff_map] using this)
    have hcx : (Ψ.map (evalRingHom (v080867 O a))).eval (v080867 O t) = 0 := by
      rw [← w419570]; exact hrel.symm
    have hcd : (Ψ.map (evalRingHom (v080867 O a))).natDegree ≤ w033410 := natDegree_map_le.trans w855228.1.1
    have w216278 : (0 : ℝ) ≤ w033410 * (1 + H) := mul_nonneg (w914767 3) (by linarith)
    have hvt := w976927 hc0 hcx hcd (fun i => by
      rw [coeff_map]; exact w777826 (w855228.1.2 i) (fun j => w855228.2 i j) w216278 _)
    have w895930 : w588340 t y P = 0 := hM.root
    have w360830 := (w966050 hV w382930 w598112 P).2
    rw [w895930, w135205] at w360830
    have w089276 : P.map (evalRingHom (v080867 O t)) ≠ 0 := fun h => w724483 (by
      have := congrArg (fun p => coeff p P.natDegree) h; simpa [coeff_map] using this)
    have w666535 : (P.map (evalRingHom (v080867 O t))).eval (v080867 O y) = 0 := by
      rw [← w419570]; exact w360830.symm
    have hvy := w976927 w089276 w666535 (natDegree_map_le.trans hP.1) (fun i => by
      rw [coeff_map]
      exact w777826 (hP.2 i) (fun j => (w189626 P i j).2.trans w550723) hH _)
    have hvb := w394611.2
    set X := 1 + H + ht (v080867 O a) with hX
    have hva := w324144 (v080867 O a)
    have w531241 := w324144 (v080867 O t)
    have hX1 : 1 ≤ X := by linarith
    set e : ℝ := (w033410 : ℝ) + 1 with he
    have he1 : 1 ≤ e := by linarith [w914767 3]
    have w674330 : 1 + (w033410 : ℝ) * (1 + H) + ht (v080867 O a) ≤ e * X := by
      have := mul_nonneg (w914767 3) hva; rw [he, hX]; nlinarith
    have w399631 : 2 * e ^ 3 * (1 + (w033410 : ℝ) * (1 + H) + ht (v080867 O a)) ≤ 2 * e ^ 4 * X := by
      calc _ ≤ 2 * e ^ 3 * (e * X) := by gcongr
        _ = _ := by ring
    have w514551 : 1 ≤ e ^ 4 * X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ he1) hX1
    have w059755 : ht (v080867 O t) ≤ 3 * e ^ 5 * X := by
      calc _ ≤ e * (1 + 2 * e ^ 3 * (1 + (w033410 : ℝ) * (1 + H) + ht (v080867 O a))) := hvt
        _ ≤ e * (3 * e ^ 4 * X) := by gcongr; linarith
        _ = _ := by ring
    set m : ℝ := (g : ℝ) + 1 with hm
    have hm1 : 1 ≤ m := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    set U := (1 + 3 * e ^ 5) * X with hU
    have w630743 : 1 + H + ht (v080867 O t) ≤ U := by rw [hU]; nlinarith
    have w574061 : 0 ≤ e ^ 5 := by positivity
    have w721042 : 1 ≤ U := by rw [hU]; nlinarith
    have w367541 : 1 ≤ m ^ 3 * U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) w721042
    have w840553 : ht (v080867 O y) ≤ 3 * m ^ 4 * U := by
      calc _ ≤ m * (1 + 2 * m ^ 3 * (1 + H + ht (v080867 O t))) := hvy
        _ ≤ m * (1 + 2 * m ^ 3 * U) := by gcongr
        _ ≤ m * (3 * m ^ 3 * U) := by gcongr; linarith
        _ = _ := by ring
    have hN : ht (v080867 O b) ≤ (w930921 : ℝ) * (1 + 3 * e ^ 5 + 3 * m ^ 4 * (1 + 3 * e ^ 5)) * X := by
      calc _ ≤ (w930921 : ℝ) * (1 + H + ht (v080867 O t) + ht (v080867 O y)) := hvb
        _ ≤ (w930921 : ℝ) * (X + 3 * e ^ 5 * X + 3 * m ^ 4 * U) := by
          gcongr
          linarith
        _ = _ := by rw [hU]; ring
    have nat : w930921 * (1 + 3 * (w033410 + 1) ^ 5 + 3 * (g + 1) ^ 4 * (1 + 3 * (w033410 + 1) ^ 5)) ≤ G^[20] g := by
      have w560602 := (w901874 hG (le_refl w033410) (w624511 (x := 1) (by norm_num))).1
      have w531508 := (w901874 hG w560602 ((w624511 (x := 5) (by norm_num)).trans (mono (by norm_num)))).2.2
      have w142267 := (w901874 hG ((w624511 (x := 3) (by norm_num)).trans (mono (by norm_num))) w531508).2.1
      have a7 := (w901874 hG ((w624511 (x := 1) (by norm_num)).trans (mono (by norm_num))) w142267).1
      have w810668 := (w901874 hG w731638 (w624511 (x := 1) (by norm_num))).1
      have w623347 := (w901874 hG w810668 ((w624511 (x := 4) (by norm_num)).trans (mono (by norm_num)))).2.2
      have w355749 := (w901874 hG ((w624511 (x := 3) (by norm_num)).trans (mono (by norm_num))) w623347).2.1
      have w709898 := (w901874 hG (w355749.trans (mono (by norm_num))) a7).2.1
      have w858088 := (w901874 hG (a7.trans (mono (by norm_num))) w709898).1
      have w701588 := (w901874 hG (mono (i := 6) (j := 9) (by norm_num)) w858088).2.1
      exact w701588.trans (mono (by norm_num))
    have w510818 : ((w930921 : ℕ) : ℝ) * (1 + 3 * e ^ 5 + 3 * m ^ 4 * (1 + 3 * e ^ 5)) ≤ G^[20] g := by
      have := (Nat.cast_le (α := ℝ)).mpr nat
      rw [he, hm]; push_cast at this ⊢; exact this
    have : ht (v080867 O b) ≤ (G^[20] g : ℝ) * X :=
      hN.trans (mul_le_mul_of_nonneg_right w510818 (by linarith))
    linarith
  have w839725 : g ≤ G g := ((w174552 G hG).1 g).le
  have w441057 : ∀ c ∈ S, (w065886 c).encard ≤ G^[7] g := by
    intro c _
    set H1 := H + ht (-c) with w119855
    have hc1 : 0 ≤ ht (-c) := w324144 _
    have w813697 : 0 ≤ H1 := by linarith
    have hrep := w296842 hG w813697 (w645148 ha le_rfl (by linarith))
      (w595281 (t := t) (y := y) (g := g) w813697 (-c) (by linarith))
    have w713276 : a + algebraMap F K (-c) ≠ 0 := by
      intro h; apply w592256
      rw [map_neg, ← sub_eq_add_neg, sub_eq_zero] at h
      rw [h]; exact isAlgebraic_algebraMap c
    have w417284 : (1 : ℝ) ≤ G g := by
      exact_mod_cast Nat.succ_le_of_lt ((Nat.zero_le g).trans_lt ((w174552 G hG).1 g))
    have w817691 : v319926 P ≤ G g * (1 + H1) := by nlinarith
    have := w745810 hV hG hM ⟨hP.1.trans w839725, fun i => (hP.2 i).trans w839725⟩ w817691
      hrep w713276
    rw [show G^[7] g = G^[6] (G g) from Function.iterate_succ_apply G 6 g]
    exact (Set.encard_le_encard fun O hO => Or.inl hO).trans this
  have hn : finrank F⟮t⟯ K ≤ g := hrank ▸ hP.1
  have w760782 : P.leadingCoeff.natDegree ≤ g := hP.2 _
  have w467131 : w725258.encard ≤ w930921 := w745810 hV hG hM hP w550723 hb w055743
  have w550079 : w920358.encard ≤ w930921 := w745810 hV hG hM hP w550723 ha ha0
  have w374389 : Ti.encard ≤ (2 * finrank F⟮t⟯ K : ℕ) := w204361 hV hM.transcendental hfin
  have w886676 : w205746.encard ≤ (P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) : ℕ) :=
    w174426 hV hM.transcendental hfin w262404
  have w363899 : (⋃ c ∈ S, w065886 c).encard ≤ (S.card * G^[7] g : ℕ) := by
    refine (Finset.set_encard_biUnion_le S w065886).trans ?_
    refine (Finset.sum_le_card_nsmul S _ _ w441057).trans ?_
    simp [nsmul_eq_mul]
  have w279961 : S.card ≤ w033410 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (w855228.1.2 i0))
  have u1 := Set.encard_union_le w725258 w920358
  have w780697 := Set.encard_union_le (w725258 ∪ w920358) Ti
  have w991243 := Set.encard_union_le (w725258 ∪ w920358 ∪ Ti) w205746
  have u4 := Set.encard_union_le (w725258 ∪ w920358 ∪ Ti ∪ w205746) (⋃ c ∈ S, w065886 c)
  have total : (w725258 ∪ w920358 ∪ Ti ∪ w205746 ∪ ⋃ c ∈ S, w065886 c).encard ≤ ((w930921 + w930921 + 2 * finrank F⟮t⟯ K +
      P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) + S.card * G^[7] g : ℕ) : ℕ∞) := by
    simp only [Nat.cast_add]
    exact u4.trans (add_le_add (w991243.trans (add_le_add (w780697.trans (add_le_add
      (u1.trans (add_le_add w467131 w550079)) w374389)) w886676)) w363899)
  have t1 := (w901874 hG (le_refl w930921) (le_refl w930921)).1
  have t2 := (w901874 hG (w624511 (x := 2) (by norm_num)) (hn.trans w731638)).2.1
  have w823203 := (w901874 hG ((w760782.trans w731638).trans (mono (by norm_num))) t2).2.1
  have w748634 := (w901874 hG (w279961.trans (mono (i := 3) (j := 7) (by norm_num)))
    (le_refl (G^[7] g))).2.1
  have w874698 := (w901874 hG t1 (t2.trans (mono (by norm_num)))).1
  have w673434 := (w901874 hG w874698 (w823203.trans (mono (by norm_num)))).1
  have w105799 := (w901874 hG w673434 (w748634.trans (mono (by norm_num)))).1
  exact (Set.encard_le_encard hsub).trans (total.trans (by exact_mod_cast w105799.trans (mono (by norm_num))))

end w387988.w897473.w251721
