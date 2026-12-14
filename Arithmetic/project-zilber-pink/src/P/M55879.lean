import P.M41317
import P.M28994
import P.M89864
set_option autoImplicit false
noncomputable section

section
namespace w228282.w642562.w172155
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274 w177209)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w527224 (v574918 v657442 w977481 w590911 w385141 w488775 v074912 w965520 v132272 w364621 w080832 v782116 w617739 w046834 v163401 w849500 w383030 v166931 w892296 w239502)
variable {g r M m n : ℕ}
open NumberField
open w810138.w527224.w456837 (w497977)
set_option maxHeartbeats 600000 in
theorem w464170 (w123711 : w486896) (l : w326116) (h0 : v019152) : w002197 → w550070 → w785727 → w460226 → w810138.w527224.w102575 → w930260 → w701186 → w339482 := by
  intro hC h1 w606828 w133764 w513829 wt hM g M lw r R₀ hB₀ hg₀ hr₀ w140021 w156860
  have M0 := w651982 lw
  classical
  obtain ⟨m, I, w451402, hI⟩ := w818202 g r M
  have w887801 := w056784.R.w286677 hB₀ hg₀ hr₀ w140021
  have w858537 := w056784.R.w249631 hB₀ hg₀ w140021
  have w240949 : m ≤ w299695.E 2 R₀ := (by refine w299695.up (w299695.v791119 (k := 1) hB₀ ?_) (by norm_num); rw [w451402]; repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide))
  clear w451402
  obtain ⟨C, c, w395962, w232015, hC⟩ := hC g r M m lw _ (hB₀.E 2) (w299695.w718892 2 hg₀) (w299695.w718892 2 hr₀) (w299695.w718892 2 w140021) w240949
    (w156860.mono (w299695.w633640 _ _))
  rw [w299695.w579519] at w395962 w232015 hC
  obtain ⟨N₀, w022880, diag⟩ := w355722 w123711 l g r
  obtain ⟨c', 𝒯, w113447, -⟩ := lw.2.1 g (.inl rfl)
  have w841755 := hM g r M c' 𝒯 w113447
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (w529675 g M × Finset (w247873 g r M) × w247873 g r M) = n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (w247873 g r M) = q := ⟨_, rfl⟩
  have w565678 : n ≤ w299695.E 2 R₀ := (by refine w299695.up (w299695.v791119 (k := 1) hB₀ ?_) (by norm_num); rw [← hn, Fintype.card_prod, Fintype.card_prod, Fintype.card_finset]; repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide))
  rw [hq] at w887801
  obtain ⟨w188036, w121770, w971338⟩ := ((((w299695.w086616.const 2).mul w299695.w086616.v011996).mul (w299695.w086616.const (n * (m * (q + 6))))).add (w299695.w086616.const 2)).ex
  have w090579 : w188036 ≤ w299695.E 70 R₀ := (by refine w299695.up (w299695.v791119 (k := 2) hB₀ ?_) (by norm_num); rw [w121770]; repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide))
  obtain ⟨e, w261193, he⟩ := w299695.w086616.ex <| (w299695.w086616.const (M + 1 + N₀)).add ((w299695.w086616.const (n + 1)).mul
    (((((w299695.w086616.const 2).mul w299695.w086616.v011996).mul (w299695.w086616.const (n * (m * (q + 6))))).add (w299695.w086616.const 2)).pow c))
  refine ⟨2 * e, (by refine w299695.up (w299695.v791119 (k := 68) hB₀ ?_) (by norm_num); rw [w261193, w022880]; repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide)),
    fun A A2 => ?_⟩
  clear w261193 w022880 w121770 w887801 w858537 w240949 w395962 w232015 w565678
  obtain ⟨a, w917460, a2, a1, top⟩ := w382329 A2
  replace top := top e _ (he a a2)
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * (q + 6))) + 2 = P := ⟨_, rfl⟩
  simp only [hP] at top
  push_cast at top
  have w579066 : (0 : ℝ) ≤ (P : ℝ) ^ c := pow_nonneg (Nat.cast_nonneg _) _
  have w247127 : (0 : ℝ) ≤ n * (P : ℝ) ^ c := mul_nonneg (Nat.cast_nonneg _) w579066
  have w187560 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have w850106 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  obtain ⟨B, w355865, hC⟩ := hC P (by omega)
  refine ⟨B, w917460 ▸ w299695.up (w056784.R.shift (hB₀.E 70) (w299695.w848451 (by norm_num) _) w090579
    ((hP.symm.trans_le (w971338 a a2)).trans Nat.lt_two_pow_self.le) w355865), fun 𝔲 T T' k _ y y' hu hy hy' => ?_⟩
  clear w355865 w090579 w971338
  have w783849 := w552000 y
  have t0 : 0 ≤ ht y / A := by positivity
  have emp : T' ∈ w059429 (w457624 g r M) (w228282.v460018 (v482476 g 𝔲) T) → w654877 k (fun O => w337852 (w022064 (w228282.co M T)) (w022064 (w228282.co M T')) O ∧
      (w704813 M T' O ∧ ¬ v261831 M ⊥ T' O) ∧ (T' ∉ w059429 (w457624 g r M) (w228282.v460018 (v482476 g 𝔲) T) ∨ v261831 M 𝔲 T' O)) (ht y / A + A ^ (2 * e)) :=
    fun h => w883993 (by positivity) fun O ⟨_, p, q⟩ => q.elim (· h) fun ⟨χ, x, _, t⟩ =>
      p.2 ⟨χ, x, fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; simp [w693447], t⟩
  by_cases eq : w022064 (w228282.co M T') = w022064 (w228282.co M T)
  · obtain ⟨x, hx⟩ := (w841755.off T hy.1).2 none
    obtain ⟨γ, g1, g2⟩ := w841755.sep T hy.1 T' hy'.1 (w958780 (fun z => hx (congrFun z _)) eq)
    exact ⟨.inr (g2 ▸ diag 𝔲 γ _ (w822929 l g1) (by linarith) T hy.1), .inl (emp ⟨γ, g1, T, w529582 _ hy.1, g2⟩)⟩
  by_cases out : ∃ t, v426013 (M := M) 𝔲 (P ^ c) B T T' (.inl t)
  · obtain ⟨t, o⟩ := out
    obtain ⟨nb, 𝔫, n1, -, w570428, w074350, γ, g1, T₁, g2, w731638⟩ := w404916 o (by linarith : (P : ℝ) ^ c ≤ A ^ (2 * e))
    refine ⟨.inr nb, or_iff_not_imp_left.2 fun h => ⟨𝔫, n1, w074350, fun s => h (emp ?_), w570428⟩⟩
    have := w748833 w123711 l (w822929 l g1) 𝔲 hy'.1 (s g2)
    rw [← w731638] at this
    exact ⟨γ⁻¹, inv_mem g1, _, ⟨w893910 w123711 l (w822929 l g1) hy'.1, by simpa using neg_mem this.2⟩,
      (w303234 w123711 l (w822929 l g1) hy'.1).symm⟩
  obtain ⟨H, hb, hH⟩ := w126813 y
  have alg : ∀ x : k, IsAlgebraic ℚ (x : ℂ) := fun x => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  have w617143 : w642562.w882505 M ^ (8 * M ^ 2) = 1 := w810138.w527224.R.w145105 M0
  have w533896 : 8 * M ^ 2 ≠ 0 := by positivity
  have cls : ∀ i, w654877 k (w588463 y y' i) ((m * (q + 6) : ℕ) * (ht y + 1) / P + P ^ c) := by
    rintro ⟨c₀, U, c₁⟩
    by_cases ex : ∃ O, w588463 y y' (c₀, U, c₁) O
    swap
    · exact w883993 (by positivity) (not_exists.1 ex)
    obtain ⟨O₁, v₁, tr, ne, -, un₁, -, σ₁, i₁, s₁⟩ := ex
    obtain ⟨u, hu₁⟩ : ∃ u : w247873 g r M → k, ∀ x, y (x, none, c₀) = u x := ⟨_, fun _ => rfl⟩
    obtain ⟨u', hu₂⟩ : ∃ u' : w247873 g r M → k, ∀ x, y' (x, none, c₀) = u' x := ⟨_, fun _ => rfl⟩
    have w012213 : ∀ x, (u x : ℂ) = F.v343061 (w228282.co M) (none, c₀) T x := fun x => hu₁ x ▸ hy.2.2 _
    have w411761 : ∀ x, (u' x : ℂ) = F.v343061 (w228282.co M) (none, c₀) T' x := fun x => hu₂ x ▸ hy'.2.2 _
    have bu : ∀ x, w448691 H (u x) 1 := fun x => hu₁ x ▸ hb _
    replace s₁ : ∀ x, σ₁ (u x) = u' x := fun x => hu₁ x ▸ hu₂ x ▸ s₁ _
    have w241320 : ∀ x, w448691 H (u' x) 1 := fun x => ⟨(bu x).1, (w506856 h0 σ₁ (s₁ x)).trans_le (bu x).2⟩
    simp only [hu₁, hu₂] at ne un₁
    have w479562 : ∀ x ∈ U, u' x ≠ 0 := fun x h z => by simpa [z] using un₁ x h
    have u0 : ∀ x ∈ U, u x ≠ 0 := fun x h z => w479562 x h (by simpa [z] using (s₁ x).symm)
    obtain ⟨x₀, hx₀⟩ := tr.2 none
    have d : w228282.co M T (none, c₀) ≠ 0 := fun z => u0 _ hx₀ (Subtype.ext ((w012213 _).trans (by rw [F.v343061, z, div_zero]; rfl)))
    have d' : w228282.co M T' (none, c₀) ≠ 0 := fun z =>
      w479562 _ hx₀ (Subtype.ext ((w411761 _).trans (by rw [F.v343061, z, div_zero]; rfl)))
    have z0 : u c₁ - u' c₁ ≠ 0 := sub_ne_zero.2 ne
    obtain ⟨ξ, yz, w884323, w816662, w443500, w619415, w090252, w661104, -, w264725⟩ := hI k (u c₁ - u' c₁) ⟨_, hy.2.1⟩ (∏ x ∈ U, u x)⁻¹
      (∏ x ∈ U, u' x)⁻¹ u u' (fun x => (u x - u' x) / (u c₁ - u' c₁)) fun _ => 0
    have hat : w588642 I c₀ T T' fun i => ξ i :=
      ⟨hy.1, hy'.1, d, d', by simp only [w884323], fun x => ⟨by simp only [w619415, w012213], by simp only [w090252, w411761]⟩⟩
    have his : Is I C P ξ (.inl (U, c₁)) := by
      refine ⟨tr, ?_, ?_, by rw [yz, w619415, w090252], fun x => by rw [yz, w619415, w090252, w661104, mul_div_cancel₀ _ z0]⟩
      · simp only [w816662, w619415]; exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 u0)
      · simp only [w443500, w090252]; exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 w479562)
    have w958913 : Is I C P (fun i => (ξ i : ℂ)) (.inl (U, c₁)) :=
      ⟨tr, by simpa using congrArg (algebraMap k ℂ) his.2.1, by simpa using congrArg (algebraMap k ℂ) his.2.2.1,
        congrArg (algebraMap k ℂ) his.2.2.2.1, fun x => congrArg (algebraMap k ℂ) (his.2.2.2.2 x)⟩
    have w094963 : O₁.valuation ((8 * M ^ 2 : ℕ) : ℂ) = 1 := by
      obtain ⟨j, hj⟩ : 8 ∣ M := Dvd.dvd.trans (by norm_num) lw.1
      have le : ∀ x : ℕ, O₁.valuation (x : ℂ) ≤ 1 := fun x => (O₁.valuation_le_one_iff _).2 (natCast_mem O₁ x)
      refine le_antisymm (le _) ?_
      have : O₁.valuation ((M : ℂ) ^ 3) = O₁.valuation ((8 * M ^ 2 : ℕ) : ℂ) * O₁.valuation (j : ℂ) := by
        rw [← map_mul, pow_succ' _ 2]; congr 1; nth_rewrite 1 [hj]; push_cast; ring
      rw [map_pow, v₁, one_pow] at this
      exact this.trans_le (mul_le_of_le_one_right' (le j))
    obtain ⟨μ, mk, -⟩ := w606828 g r M lw σ₁ c₀ T hy.1 T' hy'.1 d (w810138.w527224.w456837.w853338 i₁ w094963 w617143) fun x => by rw [← w012213, ← w411761, s₁]
    have w166199 : U.card ≤ q + 6 := (hq ▸ Finset.card_le_univ U).trans (Nat.le_add_right _ _)
    refine w322135 ((hC I c₀ _ T T' 𝔲 k ξ hat his (by rwa [yz]) hu (w133764 g r σ₁ T T' μ 𝔲 mk hu).1).resolve_left
      fun o => out ⟨_, o⟩) ?_ (add_le_add_left (div_le_div_of_nonneg_right (hH m (q + 6) ξ (w264725 (w448691 H · (q + 6))
        (((bu _).v121055 (w241320 _)).mono (by omega)) ((bu c₁).v156897 (w810138.w527224.w456837.w614157 w533896 (Subtype.ext w617143)) _)
        (((bu c₁).v227210 U bu).v308409.mono w166199) (((bu c₁).v227210 U w241320).v308409.mono w166199) (fun x => (bu x).mono (by omega))
        (fun x => (w241320 x).mono (by omega)) (fun x => (((bu x).v121055 (w241320 x)).v964276 ((bu _).v121055 (w241320 _))).mono (by omega))
        fun _ => (bu c₁).v156897 Height.logHeight₁_zero _)) (Nat.cast_nonneg _)) _)
    rintro O ⟨w910977, -, -, m', w316179, w382937, σ, w711549, s⟩
    simp only [hu₁, hu₂] at m' w316179 w382937
    replace s : ∀ x, σ (u x) = u' x := fun x => hu₁ x ▸ hu₂ x ▸ s _
    have mem : ∀ x, (u x : ℂ) ∈ O := fun x => w344462 w711549 (alg _) (s x ▸ m' x)
    have lt : ∀ x, O.valuation ((u x : ℂ) - u' x) < 1 := fun x => by
      rw [Valuation.map_sub_swap, ← s]; exact w711549 _ (alg _) (mem x)
    have un : ∀ x ∈ U, O.valuation (u x : ℂ) = 1 := fun x h => by
      rw [← sub_add_cancel (u x : ℂ) (u' x), Valuation.map_add_eq_of_lt_right _ (by rw [w316179 x h]; exact lt x), w316179 x h]
    have w961203 : ∀ i, (ξ i : ℂ) ∈ O := by
      refine w264725 (fun x => (x : ℂ) ∈ O) (sub_mem (mem _) (m' _))
        ((O.valuation_le_one_iff _).1 (w810138.w527224.w456837.w536944 O w533896 w617143).le) ?_ ?_ mem m' (fun x => ?_) fun _ => zero_mem O
      · rw [← O.valuation_le_one_iff]; simp [Finset.prod_eq_one un]
      · rw [← O.valuation_le_one_iff]; simp [Finset.prod_eq_one w316179]
      · rw [← O.valuation_le_one_iff]; simpa using div_le_one_of_le₀ (w382937 x) zero_le
    refine ⟨w961203, by rw [yz]; exact lt c₁, fun O' e p j pp w728383 _ vp => ?_⟩
    obtain ⟨σ', w688585, hσ'⟩ := w513829 k O O' σ e.symm w711549
    refine h1 g r M m lw I c₀ _ T T' _ C P 𝔲 (p ^ j) O' σ' hat w958913 (fun i => alg _) hu
      (pp.odd_of_ne_two (by omega)).pow (by rw [map_mul, w362644 e w910977, Nat.cast_pow, map_pow, vp, one_pow, one_mul])
      (fun i => ?_) w688585 fun x => ?_
    · have : ξ i ∈ O.comap (algebraMap k ℂ) := w961203 i
      rwa [← e] at this
    · simp only [w619415, w090252]
      exact (hσ' _ (u x).2 (s x ▸ (u' x).2)).trans (s x)
  have main : w654877 k (fun O => w337852 (w022064 (w228282.co M T)) (w022064 (w228282.co M T')) O ∧ w704813 M T' O ∧ ¬ v261831 M ⊥ T' O)
      (ht y / A + A ^ (2 * e)) := by
    refine w322135 ((wt k).1 _ Finset.univ (fun o : Option _ => o.elim (fun O => O.valuation (M : ℂ) < 1) (w588463 y y'))
      (fun o => o.elim (Real.log M) fun _ => (m * (q + 6) : ℕ) * (ht y + 1) / P + P ^ c) _ ?_ fun O _ h => ?_)
      (fun _ h => h) ?_
    · rintro (_ | i) -
      exacts [(wt k).2.1 M M0, cls i]
    · rcases ((O.valuation_le_one_iff _).2 (natCast_mem O M)).eq_or_lt with v | v
      · obtain ⟨i, hi⟩ := w924783 M0 hy hy' ((w841755.off T' hy'.1).2 none) eq v h.1 h.2.1 h.2.2
        exact ⟨some i, Finset.mem_univ _, hi⟩
      · exact ⟨none, Finset.mem_univ _, v⟩
    · simp only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]
      have := w671204 (n := n) (w := m * (q + 6)) (P := P) w783849 A2 a1 (by omega)
      have := Real.log_le_self w187560
      linarith
  exact ⟨.inl main, .inl (w322135 main (fun _ h => ⟨h.1, h.2.1⟩) le_rfl)⟩
end w228282.w642562.w172155
end
section
namespace w228282.w642562.w172155
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274 w177209)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w527224 (v574918 v657442 w977481 w590911 w385141 w488775 v074912 w965520 v132272 w364621 w080832 v782116 w617739 w046834 v163401 w849500 w383030 v166931 w892296 w239502)
variable {g r M m n : ℕ}
open NumberField
open w810138.w527224.w456837 (w497977)
set_option maxHeartbeats 600000 in
theorem w295743 (w123711 : w486896) (l : w326116) (hM : w701186) : w002197 → w903031 → w930260 → w971503 → w376138 := by
  intro hC h2 wt w747348 g M lw r R₀ hB₀ hg₀ hr₀ w140021 w156860
  classical
  have M0 := w651982 lw
  obtain ⟨m, I, w451402, hI⟩ := w818202 g r M
  have w887801 := w056784.R.w286677 hB₀ hg₀ hr₀ w140021
  have w858537 := w056784.R.w249631 hB₀ hg₀ w140021
  have w240949 : m ≤ w299695.E 2 R₀ := (by refine w299695.up (w299695.v791119 (k := 1) hB₀ ?_) (by norm_num); rw [w451402]; repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide))
  clear w451402
  obtain ⟨C, c, w395962, w232015, hC⟩ := hC g r M m lw _ (hB₀.E 2) (w299695.w718892 2 hg₀) (w299695.w718892 2 hr₀) (w299695.w718892 2 w140021) w240949
    (w156860.mono (w299695.w633640 _ _))
  rw [w299695.w579519] at w395962 w232015 hC
  obtain ⟨w733006, n0, n1⟩ := w933852 r
  obtain ⟨c', 𝒯, w113447, hT⟩ := lw.2.1 g (.inl rfl)
  have w841755 := hM g r M c' 𝒯 w113447
  obtain ⟨q₀, hq₀⟩ : ∃ q, Fintype.card (w529675 g M) = q := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (w247873 g r M) = q := ⟨_, rfl⟩
  have w191004 := (w299695.w086616.const 2).mul w299695.w086616.v011996
  have w069785 := (w299695.w086616.const (C + 1)).mul w191004
  have pE := w191004.add ((w069785.mul w191004).mul (w299695.w086616.const r))
  have w153357 := (w299695.w086616.const q₀).mul ((w299695.w086616.const q₀).mul (pE.pow q))
  have w518100 := (((w299695.w086616.const 2).mul pE).add (w299695.w086616.const 1)).mul ((w299695.w086616.const 1).add (w069785.mul (w299695.w086616.const r)))
  have w462872 := ((w191004.mul (w153357.mul ((w299695.w086616.const m).mul w518100))).add pE).add (w299695.w086616.const 2)
  rw [hq] at w887801
  rw [hq₀] at w858537
  obtain ⟨e, w261193, he⟩ := w299695.w086616.ex <| (w299695.w086616.const (M + 1)).add ((w153357.add (w299695.w086616.const 1)).mul (w462872.pow c))
  refine ⟨2 * e, (by refine w299695.up (w299695.v791119 (k := 68) hB₀ ?_) (by norm_num); rw [w261193]; repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide)),
    fun A A2 T k _ y hy => or_iff_not_imp_right.2 fun nd => ?_⟩
  clear w261193 w191004 w069785 pE w153357 w518100 w462872 w887801 w858537 w240949 w395962 w232015
  obtain ⟨a, a2, a1, top⟩ := w764360 A2
  replace top := top e _ (he a a2)
  obtain ⟨⟨U₀, u1, w780697⟩, w991243⟩ := w841755.off T hy.1
  have w511153 := fun O p => w035524 (A := 2 * a) (O := O) (p := p) M0 hy ((hT _).1 u1) (Finset.prod_ne_zero_iff.1 w780697) n0
    (fun o => (n1 o).2) C (by omega)
  beta_reduce at top
  generalize 2 * a + (C + 1) * (2 * a) * (2 * a) * r = E at top w511153
  generalize (C + 1) * (2 * a) = N₀ at top w511153
  obtain ⟨n, hn⟩ : ∃ n, q₀ * (q₀ * E ^ q) = n := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, (2 * E + 1) * (1 + N₀ * r) = W := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * W)) + E + 2 = P := ⟨_, rfl⟩
  rw [hn, hW, hP] at top
  push_cast at top
  have w579066 : (0 : ℝ) ≤ (P : ℝ) ^ c := by positivity
  have w247127 : (0 : ℝ) ≤ n * (P : ℝ) ^ c := by positivity
  have w187560 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  obtain ⟨B, -, hC⟩ := hC P (by omega)
  have w783849 := w552000 y
  obtain ⟨H, hb, hH⟩ := w126813 y
  have w617143 : w642562.w882505 M ^ (8 * M ^ 2) = 1 := w810138.w527224.R.w145105 M0
  have w533896 : 8 * M ^ 2 ≠ 0 := by positivity
  have cls : ∀ (c₀ c₁ : w529675 g M) (o : w247873 g r M → ℕ), (∀ x, o x ≤ E) →
      w654877 k (w678882 (fun x => y (x, none, c₀)) w733006 C N₀ c₁ o) ((m * W : ℕ) * (ht y + 1) / P + P ^ c) := by
    intro c₀ c₁ o w774227
    by_cases ex : ∃ O, w678882 (fun x => y (x, none, c₀)) w733006 C N₀ c₁ o O
    swap
    · exact w883993 (by positivity) (not_exists.1 ex)
    obtain ⟨-, -, z0, w012489, ⟨b, hb₀⟩, cl, -⟩ := ex
    obtain ⟨z, hz⟩ : ∃ z, y ((none, c₁), none, c₀) = z := ⟨_, rfl⟩
    simp only [hz] at z0
    have w977481 : (z : ℂ) ≠ 0 := fun e => z0 (Subtype.ext e)
    have d : w228282.co M T (none, c₀) ≠ 0 := fun e => w977481 (by rw [← hz, hy.2.2, w022064, e, div_zero])
    have hS : (log z * N₀ / (Real.pi * Complex.I)) • (1 : w300491 r) ∈ w821985 ℂ (w941953 r) := Submodule.smul_mem _ _
      (Submodule.subset_span ⟨1, Submodule.subset_span isSymm_one, Matrix.map_one _ Rat.cast_zero Rat.cast_one⟩)
    have sh := w811916 l w747348 M w318180 hy.1 hS
    have w₁ := (((l.w556812 g r).2.2 T hy.1).2.2.2.2.2 _ w318180).2.2.2.ge ⟨_, hS, rfl⟩
    generalize T + v394629 g _ = T₁ at sh w₁
    replace sh : ∀ x, w228282.co M T₁ x = w228282.co M T x * z ^ (N₀ * w733006 x.1) := fun x => by
      have e : w443216 1 x.1 = w733006 x.1 := by
        have := congrArg (Rat.cast : ℚ → ℂ) (n1 x.1).1
        rw [w443216, one_mulVec]
        simpa [dotProduct] using this.symm
      have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [sh, w633832, e, w810138.ex]
      nth_rewrite 2 [← exp_log w977481]
      rw [← exp_nat_mul]
      congr 2; push_cast; field_simp
    have d₁ : w228282.co M T₁ (none, c₀) = w228282.co M T (none, c₀) := by rw [sh, n0]; simp
    have p₁ : w703009 M T₁ k fun i => y i * z ^ (N₀ * w733006 i.1.1) / z ^ (N₀ * w733006 i.2.1) := ⟨w₁.1, hy.2.1, fun i => by
      rw [w022064, sh, sh, ← div_mul_div_comm, ← mul_div_assoc]
      simp [hy.2.2, w022064]⟩
    obtain ⟨u, hu⟩ : ∃ u : w247873 g r M → k, ∀ x, y (x, none, c₀) * z ^ (N₀ * w733006 x.1) = u x := ⟨_, fun _ => rfl⟩
    have w986091 : u (none, c₁) = z := by rw [← hu, hz, n0]; simp
    have u0 : ∀ x, u x = 0 ↔ y (x, none, c₀) = 0 := fun x => by rw [← hu, mul_eq_zero, or_iff_left (pow_ne_zero _ z0)]
    have w916319 : ∀ x, w228282.co M T x ≠ 0 → u x ≠ 0 := fun x h e => div_ne_zero h d
      ((hy.2.2 (x, none, c₀)).symm.trans (by rw [(u0 x).1 e]; rfl))
    have w012213 : ∀ x, (u x : ℂ) = F.v343061 (w228282.co M) (none, c₀) T₁ x := fun x => by
      rw [F.v343061, d₁, sh, mul_div_right_comm, ← hu]
      simp [hy.2.2, w022064]
    have bu : ∀ x, w448691 H (u x) (1 + N₀ * r) := fun x => hu x ▸ ((hb _).mul ((hz ▸ hb _ : w448691 H z 1).pow _)).mono
      (by rw [mul_one]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (n1 _).2.1) 1)
    have w188202 : ∀ x, w448691 H (u x) W := fun x => (bu x).mono (hW ▸ Nat.le_mul_of_pos_left _ (by omega))
    have w804524 : ∀ x, w448691 H (u x ^ o (none, c₁) / z ^ o x) W := fun x =>
      (((bu x).pow _).v964276 ((w986091 ▸ bu _ : w448691 H z _).pow _)).mono (by
        rw [← add_mul, ← hW]; exact Nat.mul_le_mul_right _ (by have := w774227 x; have := w774227 (none, c₁); omega))
    obtain ⟨ξ, yz, w884323, -, -, w619415, w090252, w661104, w170230, w264725⟩ := hI k z ⟨_, hy.2.1⟩ 0 0 u u
      (fun x => u x ^ o (none, c₁) / z ^ o x) fun x => (u x ^ o (none, c₁) / z ^ o x)⁻¹
    have hat : w588642 I c₀ T₁ T₁ fun i => ξ i := ⟨w₁.1, w₁.1, d₁ ▸ d, d₁ ▸ d, by simp only [w884323],
      fun x => ⟨by simp only [w619415, w012213], by simp only [w090252, w012213]⟩⟩
    have his : Is I C P ξ (.inr (Finset.univ.filter fun x => u x = 0, o, c₁)) := by
      refine ⟨by simpa [w986091] using z0, w012489, fun x => (w774227 x).trans (by omega), by rw [yz, w619415, w986091], fun x => by rw [w619415, w090252],
        fun x h => by simpa [w619415] using h, fun x h => ⟨by rw [w619415, yz, w661104, mul_div_cancel₀ _ (pow_ne_zero _ z0)], ?_⟩,
        ⟨Finset.univ.filter fun x => ¬ u x = 0, ⟨⟨U₀, (hT _).1 u1, fun x h => Finset.mem_filter.2
          ⟨Finset.mem_univ _, w916319 _ (Finset.prod_ne_zero_iff.1 w780697 x h)⟩⟩, fun o => (w991243 o).imp fun x h =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, w916319 _ h⟩⟩, (Finset.disjoint_filter_filter_not _ _ _).symm⟩,
        ⟨b, fun x h => (hb₀ x h).imp_left fun e => Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩⟩, N₀,
        fun x h => (n1 x.1).1 ▸ cl x fun e => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩)⟩
      rw [w661104, w170230]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using h)) (pow_ne_zero _ z0))
    have w277002 := (w188202 (none, c₁)).v156897 (y := 0) Height.logHeight₁_zero W
    refine w322135 ((hC I c₀ _ T₁ T₁ (w941953 r) k ξ hat his (by rwa [yz]) w318180 rfl).resolve_left
      fun o => nd (w383961 w123711 l hy.1 w₁ o (by linarith))) ?_ (add_le_add_left (div_le_div_of_nonneg_right
        (hH m W ξ (w264725 (w448691 H · W) (w986091 ▸ w188202 _) (w277002.v156897 (w810138.w527224.w456837.w614157 w533896 (Subtype.ext w617143)) _) w277002 w277002 w188202 w188202 w804524
          fun x => (w804524 x).v308409)) (Nat.cast_nonneg _)) _)
    rintro O ⟨w910977, -, -, -, -, π, w837908, w553975, w382937, ord⟩
    simp only [hz, hu, ne_eq, ← u0] at ord
    have w586492 : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun e => w837908 (Subtype.ext e)
    have w438876 : O.valuation (z : ℂ) = O.valuation (π : ℂ) ^ o (none, c₁) := w986091 ▸ ord _ (w986091 ▸ z0)
    have mem : ∀ x, (u x : ℂ) ∈ O := fun x => by
      by_cases e : u x = 0
      · rw [e]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, ord x e]; exact pow_le_one' w553975.le _
    have un : ∀ x, u x ^ o (none, c₁) / z ^ o x = 0 ∨ O.valuation ((u x ^ o (none, c₁) / z ^ o x : k) : ℂ) = 1 := fun x => by
      by_cases e : u x = 0
      · left; rw [e, zero_pow w012489.ne', zero_div]
      · right
        simp only [IntermediateField.coe_div, SubmonoidClass.coe_pow, map_div₀, map_pow]
        rw [ord x e, w438876, ← pow_mul, ← pow_mul, mul_comm]
        exact div_self (pow_ne_zero _ w586492)
    refine ⟨w264725 (fun x => (x : ℂ) ∈ O) (w986091 ▸ mem _) ((O.valuation_le_one_iff _).1 (w810138.w527224.w456837.w536944 O w533896 w617143).le)
      (zero_mem O) (zero_mem O) mem mem (fun x => ?_) fun x => ?_, by rw [yz, w438876]; exact pow_lt_one' w553975 w012489.ne',
      fun O' e p j pp w728383 _ vp => ?_⟩
    · rcases un x with e | e
      · rw [e]; exact zero_mem O
      · exact (O.valuation_le_one_iff _).1 e.le
    · rcases un x with e | e
      · rw [e, _root_.inv_zero]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀, e, _root_.inv_one]
    have s := w118672 e
    obtain ⟨N, s', w456038, w475049, w303567, w824431⟩ := h2 g r M lw c₀ T₁ k _ (w941953 r) p j (o (none, c₁)) O' z π p₁ (d₁ ▸ d) w318180 pp (by omega)
      (by rw [map_mul, w362644 e w910977, vp, one_mul]) π.2 (fun e => w837908 (Subtype.ext e)) ((s.lt_one_iff_lt_one (x := π)).1 w553975)
      (fun x hx h => (s ⟨x, hx⟩ π).1 (w382937 ⟨x, hx⟩ ((s.lt_one_iff_lt_one (x := ⟨x, hx⟩)).2 h)))
      (by simpa using (s.eq_iff (r := z) (s := π ^ o (none, c₁))).1 (by simpa using w438876))
      fun h => by have := Nat.le_of_dvd w012489 h; have := w774227 (none, c₁); omega
    rw [yz]
    exact ⟨N, s', w456038, w475049, w303567, fun a η D i _ => w824431 a η D i⟩
  have f1 := w720554 wt (fun i O => y i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y i : ℂ) ≤ O.valuation (π : ℂ) ^ (2 * a))
    (fun i => Height.logHeight₁ (y i) / Module.finrank ℚ k / (2 * a : ℕ)) (k := k) fun i => by
      by_cases w253539 : y i = 0
      · exact w883993 (div_nonneg (div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          fun O h => h.1 w253539
      · exact w322135 ((wt k).2.2.1 (y i) (2 * a) w253539 (by omega)) (fun O h => h.2) le_rfl
  have f2 := w720554 wt _ _ fun c₀ => w720554 wt _ _ fun c₁ => w720554 wt _ _ fun o : w247873 g r M → Fin E =>
    cls c₀ c₁ (fun x => o x) fun x => (o x).2.le
  rw [← Finset.sum_div, ← Finset.sum_div, ← ht] at f1
  rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, hq₀, Fintype.card_fun,
    Fintype.card_fin, hq, smul_smul, smul_smul, mul_assoc q₀, hn, nsmul_eq_mul] at f2
  refine w322135 (w359202 wt ((wt k).2.1 M M0) (w359202 wt f1 f2 fun _ _ h => h) fun O ⟨p, pp, vp⟩ h => ?_) (fun _ h => h) ?_
  · refine ((O.valuation_le_one_iff _).2 (natCast_mem O M)).lt_or_eq.imp_right fun v => or_iff_not_imp_left.2 fun hn => ?_
    exact w511153 O p pp vp v h fun i w253539 π w553975 => not_le.1 fun le => hn ⟨i, w253539, π, w553975, le⟩
  · have := w671204 (n := n) (w := m * W) (P := P) w783849 A2 a1 (by omega)
    have := Real.log_le_self w187560
    have : ht y / (2 * a : ℕ) ≤ ht y / A / 2 := by
      rw [div_div]; exact div_le_div_of_nonneg_left w783849 (by positivity) (by push_cast; linarith)
    linarith
end w228282.w642562.w172155
end
