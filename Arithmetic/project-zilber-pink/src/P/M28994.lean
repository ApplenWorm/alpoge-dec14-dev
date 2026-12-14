import P.M78870
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w172155
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274 w177209)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w527224 (v574918 v657442 w977481 w590911 w385141 w488775 v074912 w965520 v132272 w364621 w080832 v782116 w617739 w046834 v163401 w849500 w383030 v166931 w892296 w239502)
variable {g r M m n : ℕ}
open NumberField
open w810138.w527224.w456837 (w497977)

theorem w344462 {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : w521768 O σ) {x : ℂ} (hx : IsAlgebraic ℚ x) (m : σ x ∈ O) :
    x ∈ O := by
  by_contra n
  have x0 : x ≠ 0 := fun e => n (e ▸ zero_mem O)
  have a := O.mem_nonunits_iff.1 (O.inv_mem_nonunits_iff.2 (.inr n))
  have b := O.valuation.map_add_lt (h _ hx.inv ((O.valuation_le_one_iff _).1 a.le)) a
  rw [sub_add_cancel, map_inv₀, ← O.mem_nonunits_iff, O.inv_mem_nonunits_iff] at b
  exact b.elim ((map_ne_zero σ).2 x0) (· m)
def w588463 {k : w870640} (y y' : w247873 g r M × w247873 g r M → k) (i : w529675 g M × Finset (w247873 g r M) × w247873 g r M) (O : ValuationSubring ℂ) :
    Prop := O.valuation (M : ℂ) = 1 ∧ w161086 i.2.1 ∧ y (i.2.2, none, i.1) ≠ y' (i.2.2, none, i.1) ∧
  (∀ c, (y' (c, none, i.1) : ℂ) ∈ O) ∧ (∀ c ∈ i.2.1, O.valuation (y' (c, none, i.1) : ℂ) = 1) ∧
  (∀ c, O.valuation ((y (c, none, i.1) : ℂ) - y' (c, none, i.1)) ≤
    O.valuation ((y (i.2.2, none, i.1) : ℂ) - y' (i.2.2, none, i.1))) ∧ ∃ σ, w521768 O σ ∧ ∀ j, σ (y j) = y' j
theorem w924783 (M0 : 0 < M) {T T' : w300491 (g + r)} {k : w870640} {y y' : w247873 g r M × w247873 g r M → k} (hy : w703009 M T k y)
    (hy' : w703009 M T' k y') (off : ∃ c, w228282.co M T' (none, c) ≠ 0) (ne : w022064 (w228282.co M T') ≠ w022064 (w228282.co M T))
    {O : ValuationSubring ℂ} (w910977 : O.valuation (M : ℂ) = 1) (mv : w337852 (w022064 (w228282.co M T)) (w022064 (w228282.co M T')) O)
    (w902116 : w704813 M T' O) (w408590 : ¬ v261831 M ⊥ T' O) : ∃ i, w588463 y y' i O := by
  classical
  haveI : Nonempty (w529675 g M) := ⟨fun _ => ⟨0, M0⟩⟩
  choose c hc using fun o => Finite.exists_max fun c => O.valuation (w228282.co M T' (o, c))
  have d0 : O.valuation (w228282.co M T' (none, c none)) ≠ 0 := fun e => by
    obtain ⟨c', h⟩ := off
    exact h ((map_eq_zero _).1 (le_zero_iff.1 (e ▸ hc none c')))
  have top : ∀ o, O.valuation (w228282.co M T' (o, c o)) = O.valuation (w228282.co M T' (none, c none)) := by
    rintro (_ | p)
    · rfl
    by_contra n
    refine w408590 ⟨Pi.single p 1, c, fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; simp [w693447], hc, ?_⟩
    rwa [Finset.prod_eq_single p (fun q _ hq => by rw [Pi.single_eq_of_ne hq, zpow_zero]) (by simp), Pi.single_eq_same,
      zpow_one, map_div₀, Ne, div_eq_one_iff_eq d0]
  have v : ∀ x, O.valuation (y' (x, none, c none) : ℂ) =
      O.valuation (w228282.co M T' x) / O.valuation (w228282.co M T' (none, c none)) := fun x => by rw [hy'.2.2, w022064, map_div₀]
  obtain ⟨σ, s1, s2⟩ := mv
  have w624511 : ∀ j, σ (y j) = y' j := fun j => by rw [hy.2.2, hy'.2.2, s2]
  obtain ⟨c₁, w382937⟩ := Finite.exists_max fun x => O.valuation ((y (x, none, c none) : ℂ) - y' (x, none, c none))
  obtain ⟨U₀, u1, w780697⟩ := w810138.w527224.w456837.w658317 M0 (fun x => O.valuation (y' ((none, x), none, c none) : ℂ) = 1) fun b =>
    (w902116 b).imp fun x h => ⟨h.1, by rw [v, le_antisymm (hc none x) (h.2 _), div_self d0]⟩
  refine ⟨(c none, Finset.univ.filter fun x => O.valuation (y' (x, none, c none) : ℂ) = 1, c₁), w910977,
    ⟨⟨U₀, u1, fun x h => Finset.mem_filter.2 ⟨Finset.mem_univ _, w780697 x h⟩⟩,
      fun o => ⟨c o, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [v, top, div_self d0]⟩⟩⟩, fun e => ne ?_,
    fun x => (O.valuation_le_one_iff _).1 ?_, fun x h => (Finset.mem_filter.1 h).2, w382937, σ, s1, w624511⟩
  · have eq : ∀ x, w228282.co M T x / w228282.co M T (none, c none) = w228282.co M T' x / w228282.co M T' (none, c none) := fun x => by
      have := w382937 x
      rw [show y (c₁, none, c none) = _ from e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero, hy.2.2,
        hy'.2.2] at this
      exact this
    have d' := (map_ne_zero _).1 d0
    have d : w228282.co M T (none, c none) ≠ 0 := fun z => by
      have := eq (none, c none)
      rw [z, div_zero, div_self d'] at this
      exact zero_ne_one this
    funext j
    rw [w022064, w022064, ← div_div_div_cancel_right₀ d', ← eq, ← eq, div_div_div_cancel_right₀ d]
  · rw [v]; exact div_le_one_of_le₀ ((hc x.1 x.2).trans_eq (top _)) zero_le

set_option maxHeartbeats 600000 in
theorem w835456 (w123711 : w486896) (l : w326116) (h0 : v019152) : w072000 := by
  intro lw hC h1 w606828 w133764 w513829 wt hM _ g
  refine w143928.mono (lw g) fun M M0 lw r => ?_
  classical
  obtain ⟨m, I, hI⟩ := w984655 g r M
  obtain ⟨C, c, hC⟩ := hC g r M m lw
  obtain ⟨N₀, diag⟩ := w473678 w123711 l g r
  obtain ⟨c', 𝒯, w113447, -⟩ := lw.2.1 g (.inl rfl)
  have w841755 := hM g r M c' 𝒯 w113447
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (w529675 g M × Finset (w247873 g r M) × w247873 g r M) = n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (w247873 g r M) = q := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := (w497977.const (M + 1 + N₀)).add ((w497977.const (n + 1)).mul
    (((((w497977.const 2).mul w497977.v011996).mul (w497977.const (n * (m * (q + 6))))).add (w497977.const 2)).pow c))
  refine ⟨2 * e, fun A A2 => ?_⟩
  obtain ⟨a, a2, a1, top⟩ := w764360 A2
  replace top := top e _ (he a a2)
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * (q + 6))) + 2 = P := ⟨_, rfl⟩
  simp only [hP] at top
  push_cast at top
  have w579066 : (0 : ℝ) ≤ (P : ℝ) ^ c := by positivity
  have w247127 : (0 : ℝ) ≤ n * (P : ℝ) ^ c := by positivity
  have w187560 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have w850106 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  obtain ⟨B, hC⟩ := hC P (by omega)
  refine ⟨B, fun 𝔲 T T' k _ y y' hu hy hy' => ?_⟩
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
