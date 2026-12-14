import P.M91164
import P.M74173
import P.M24869
import P.M10249

set_option autoImplicit false
noncomputable section
namespace w228282.w018871
open w810138 MvPolynomial Finset w056784 w299695 w299695.U.w980537

theorem w398810 {A κ : Type} {θ : A → κ → ℂ} {w ω : ℕ} {W : Set A} (h : w557457 θ w ω W) : w992178 θ w ω W := fun c =>
  let ⟨_, P, p1, p2, ⟨⟨k, w456038, w475049⟩, w042049⟩, w182631⟩ := h c; ⟨P, p2, ⟨⟨k, w456038.trans (Nat.cast_le.1 p1), w475049⟩, w042049⟩, w182631⟩

theorem top (l1 : v804937) (w079641 : v972529) (l : w326116) (g r M : ℕ) (lm : w779333 g M) : w734571 M (w982834 g r) := by
  obtain ⟨τ, hτ⟩ := (l1 g).2.2.2
  obtain ⟨𝔭, -, h⟩ := (l.w556812 g r).2.1
  obtain ⟨a, b, -⟩ := h _ ((l.w176739 g r).2.1 τ hτ 0 0 Matrix.isSymm_zero).1
  have s := (lm.w573453 r 𝔭 _ a).1
  rw [b] at s
  obtain ⟨T, -, e⟩ := s.1
  exact (Set.Subset.antisymm (fun _ m => (e.le m).1) fun p m => ⟨1, one_mem _, p, m, (w434710.w115685 w079641 p).symm⟩ :
    w059429 (w457624 g r M) (w982834 g r) = w982834 g r) ▸ s

theorem w730706 (fx : w409063) (l1 : v804937) (l : w326116) (w457948 : w228282.v824674) : w980537 := by
  rintro g r M b f lv hb hn hd f1 w085608 w794211 δ V ⟨𝒢, g1, hV⟩
  obtain ⟨⟨𝒯, hM⟩, -⟩ := w457948 g r M _ _ lv.good
  have hE := A.w699329 fx hM (top l1 fx.w586532 l g r M lv) (Nat.add_le_add_right hn 2) (A.w992178.mono hd (Nat.le_add_right b 2))
  have w747348 : (b + 2) ^ A.w219224 (Fintype.card (w247873 g r M)) + 1 ≤ E 1 b := w938564 hb (Le.add (Le.pow (Le.add (.v570375 le_rfl) .v952775)
    (Le.mul (Le.pow .v952775 (Le.mul (Le.add (.v570375 hn) .v952775) (Le.add (.v570375 hn) .v952775))) (Le.pow (Le.add (.v570375 hn) .v952775) .v952775))) .v952775)
  generalize (b + 2) ^ A.w219224 (Fintype.card (w247873 g r M)) = b₀ at hE w747348
  have e := Fintype.equivFin (w247873 g r M)
  generalize Fintype.card (w247873 g r M) = n at e hn
  have w611070 : Monotone fun e => f (E 1 e) := fun _ _ h => f1 (w689939 1 h)
  have f2 : ∀ x, x ≤ f (E 1 x) := fun x => (w633640 1 x).trans (w085608 _)
  have w583709 := w633640 1 b
  have u := v952775 hb hn w611070 f2 (w583709.trans (Nat.le_add_left _ δ))
  have w277002 : 65536 ≤ b := hb
  have sY : ∀ W, w348806 M V W → W ⊆ w982834 g r := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q w087246 w105579 w358612 using fun W (h : w348806 M V W) => v439092 fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f (E 1 d) → 1 ≤ d → (∀ W, w348806 M V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f (E 1 d) ∧ (∀ F ∈ Fs, w510821.w662836 ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f (E 1 d))
        Finset.univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | w348806 M V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 w560602 =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, w560602 W h l⟩⟩
  obtain ⟨t1, t2, w823203⟩ := w510821.w423606 (w510821.w091492 w510821.w175995 w510821.w452618) n (δ + E 1 b) ⊤ (fun e => f (E 1 e))
    (q '' {W | w348806 M V W}) (by omega) (by omega) w611070 f2 (Set.forall_mem_image.2 w087246) fun d p hd hp hR => by
      by_cases ex : ∃ W, w348806 M V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, w247127, w187560⟩ := ex
      obtain ⟨τ, hτ⟩ := w247127.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := v272779 fx hM hE (w747348.trans ((Nat.le_add_left _ _).trans hd)) e hp hR hτ (sY _ w247127 hτ) w187560.le
        (w358612 _ w247127)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (w105579 W h) (w358612 W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, w456038, w475049⟩, -⟩, ⟨σ, s1, s2⟩, w624511⟩ := w794211 _ V' v1 (A.w992178.mono (w398810 v3) (w633640 1 d))
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k w475049).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (w475049.totalDegree_le.trans w456038)) (by omega) fun W h l => (w358612 W h Θ k w475049).2 ?_
        have c1 : W ⊆ V' := w612424 v1.1 h.1.1 fun Q k a b => (w358612 W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine w624511 W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (w741303 (w105579 W h) (w358612 W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, w475049⟩, -⟩ := g1 P a
        exact (v2 P k w475049).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, w456038, w475049⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (w475049.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (w358612 W h P k w475049).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, w734571 M W → w734571 M W' → v753664 (co M) e r W → v753664 (co M) e r W' → W = W' := fun a b c d =>
    (w612424 b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (w612424 a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | w348806 M V W} := fun W h W' h' z => eq h.1 h'.1 (w358612 W h) (z ▸ w358612 W' h')
  have w780697 : δ + E 1 b ≤ (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) :=
    Function.monotone_iterate_of_id_le (f := fun e => E 1 (f (E 1 e)))
    (fun e => (f2 e).trans (w633640 1 _)) (Nat.zero_le (b + 2)) (δ + E 1 b)
  generalize (fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b) = ω at u w780697 ⊢
  refine ⟨t1.of_finite_image inj, (inj.ncard_image.ge.trans t2).trans u, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := v272779 fx hM hE (w747348.trans ((Nat.le_add_left _ _).trans w780697)) e (w087246 W h) (w510821.R.w744359
    ((Nat.le_self_pow (by positivity) _).trans u) (w823203 _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (w358612 W h)
  · exact absurd (a3 _ W (sY W h) (w105579 W h) (w358612 W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (w358612 W h) v2
    exact w398810 v3

theorem w122194 {A κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (e : κ' ≃ κ) (h : ∀ p i, θ' p i = θ p (e i)) (K : Set ℂ) :
    F.w704162 θ' K = F.w704162 θ K := by
  have k : ∀ {κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (e : κ' ≃ κ), (∀ p i, θ' p i = θ p (e i)) →
      F.w704162 θ' K ⊆ F.w704162 θ K := by
    rintro κ κ' θ θ' e h _ ⟨k, P, a, b, rfl⟩
    refine ⟨k, rename e P, a.rename_isHomogeneous, fun m => ?_, _root_.funext fun p => by
      rw [eval_rename]; exact congrArg (eval · P) (_root_.funext (h p))⟩
    obtain ⟨m, rfl⟩ := Finsupp.mapDomain_surjective e.surjective m
    rw [coeff_rename_mapDomain _ e.injective]; exact b m
  exact (k e h).antisymm (k e.symm fun p i => by rw [h, e.apply_symm_apply])
theorem w886097 {A κ κ' : Type} {θ : A → κ → ℂ} {θ' : A → κ' → ℂ} (e : κ' ≃ κ) (h : ∀ p i, θ' p i = θ p (e i)) {w ω : ℕ}
    {W : Set A} (d : w992178 θ' w ω W) : w992178 θ w ω W := fun c =>
  let ⟨P, a, b, z⟩ := d (e.symm ∘ c)
  ⟨P, a, b, fun p m => (congrArg (eval · P) (_root_.funext fun i => by simp [h])).trans (z p m)⟩
theorem w472684 (l : w326116) (b : w920562) {g r M R : ℕ} (lm : w779333 g M) (w595790 : w524132 R) (w785716 : w863139 g r M R) :
    ∃ (D : v974137 g r M ⊥) (e : Fin D.n ≃ w247873 g r M), w323743 D (E 1 R) ∧ ∀ T i, D.θ T i = co M T (e i) := by
  obtain ⟨⟨𝒯, hM⟩, -⟩ := b.w409611 g r M _ _ lm.good
  obtain ⟨D, e, d1, d2⟩ := w056784.v542856.w775107 l.w556812 (b.w860498 g r M _ _ lm.good) hM
  refine ⟨D, e, ⟨⟨w785716.1.trans (w633640 1 R), w785716.2.trans (w633640 1 R)⟩, (w056784.v542856.w392839 (δ := 0) w595790 (Nat.le_of_add_right_le w785716.2)
    (Nat.le_of_add_left_le w785716.2) ((w633640 95 M).trans w785716.1) (Nat.zero_le _) ?_).1,
    fun i => (d1 i).trans_le (le_trans (by norm_num) (w595790.E 1)), bot_le⟩, d2⟩
  exact ((Fintype.card_fin _).symm.trans (Fintype.card_congr e)).trans_le (w056784.v542856.w873003 g r M)

theorem box (σ : Type) [Fintype σ] (Z : ℕ) : ∃ s : Finset (MvPolynomial σ ℤ),
    s.card ≤ (2 ^ Z + 1 + 2 ^ Z) ^ (Z + 1) ^ Fintype.card σ ∧ ∀ f, w720778 Z f → f ∈ s := by
  classical
  let φ : MvPolynomial σ ℤ → (σ → Fin (Z + 1)) → ℤ := fun f m => f.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
  have inj : Set.InjOn φ {f | w720778 Z f} := fun f hf f' hf' h => MvPolynomial.ext _ _ fun m => by
    by_cases z : ∀ i, m i < Z + 1
    · simpa [φ] using congrFun h fun i => ⟨m i, z i⟩
    · obtain ⟨i, hi⟩ := not_forall.1 z
      have : ∀ f : MvPolynomial σ ℤ, w720778 Z f → f.coeff m = 0 := fun f h => by_contra fun n => hi (Nat.lt_succ_of_le
        ((monomial_le_degreeOf i (mem_support_iff.2 n)).trans ((degreeOf_le_totalDegree f i).trans h.1)))
      rw [this f hf, this f' hf']
  have mp : ∀ f ∈ {f | w720778 Z f}, φ f ∈ ((Fintype.piFinset fun _ => Icc (-2 ^ Z : ℤ) (2 ^ Z) :
      Finset ((σ → Fin (Z + 1)) → ℤ)) : Set ((σ → Fin (Z + 1)) → ℤ)) :=
    fun f h => mem_coe.2 <| Fintype.mem_piFinset.2 fun m => mem_Icc.2 (abs_le.1 (h.2 _))
  have fin := Set.Finite.of_injOn mp inj (finite_toSet _)
  refine ⟨fin.toFinset, ?_, fun f h => fin.mem_toFinset.2 h⟩
  rw [← Set.ncard_eq_toFinset_card _ fin]
  refine (Set.ncard_le_ncard_of_injOn φ mp inj (finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fun, Fintype.card_fin, Int.card_Icc]
  exact Nat.pow_le_pow_left (Int.toNat_le.2 (by push_cast; omega)) _

theorem w394621 {R w : ℕ} (w595790 : w524132 R) (hw : w ≤ R) :
    (R + R * (w + 2)) * (2 ^ R + 1 + 2 ^ R) ^ (R + 1) ^ (w + 2) ≤ E 1 R := by
  have a : ∀ i, Le i R R := fun _ => Le.v570375 le_rfl
  have c : ∀ i, Le (i + 1) R (w + 2) := fun _ => Le.add (.v570375 hw) .v952775
  have d : ∀ i, Le (i + 2) R (2 ^ R) := fun i => Le.pow .v952775 (a i)
  have h : Le 7 R _ := ((a 5).add ((a 4).mul (c 3))).mul
    ((((d 0).add (Le.v952775 (a := 1))).add (d 1)).pow (((a 1).add (Le.v952775 (a := 1))).pow (c 1)))
  exact w938564 w595790 h.mono

theorem w001209 (l : w326116) (b : w920562) (p2 : w250134.w260135) : w851296 := by
  intro z g M lv lm r w R w785716 hw
  classical
  have w595790 : w524132 R := (lv.w744622.E 95).mono w785716.1
  obtain ⟨D, e, w104601, d2⟩ := w472684 l b lm w595790 w785716
  obtain ⟨s₀, s1, s2⟩ := box (Fin (w + 2)) R
  obtain ⟨s, w624511, w886459⟩ : ∃ s : Finset (MvPolynomial (Fin (w + 2)) ℤ), s.card ≤ s₀.card ∧
      ∀ f, f ∈ s ↔ f ≠ 0 ∧ w720778 R f ∧ ∃ k, f.IsHomogeneous k :=
    ⟨s₀.filter _, card_filter_le _ _, fun f => mem_filter.trans (and_iff_right_of_imp fun h => s2 f h.2.1)⟩
  choose! k hk using fun f (h : f ∈ s) => ((w886459 f).1 h).2.2
  let 𝒢 := Set.range fun c : Fin (w + 2) → w247873 g r M =>
    (rename (Sum.inr ∘ e.symm ∘ c) (∏ f ∈ s, f) : MvPolynomial (Fin 0 ⊕ Fin D.n) ℤ)
  have pr : w294455 (E 1 R) 𝒢 := by
    rintro _ ⟨c, rfl⟩
    refine ⟨w172116 (b := (R + R * (w + 2)) * s.card) (fun t ρ r1 r2 => ?_) ((Nat.mul_le_mul_left _ (w624511.trans s1)).trans ?_),
      ∑ f ∈ s, k f, fun m' hm => ?_⟩
    · rw [aeval_rename, map_prod, norm_prod, pow_mul, pow_mul, ← mul_pow, ← prod_const]
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun f hf => (p2 _ f R (2 ^ R) ((w886459 f).1 hf).2.1.1
        (fun m => by exact_mod_cast ((w886459 f).1 hf).2.1.2 m) _ ρ r1 fun i => r2 _).trans ?_
      have : (R : ℝ) + 1 ≤ 2 ^ R := by exact_mod_cast Nat.lt_two_pow_self
      rw [Fintype.card_fin, pow_add (2 : ℝ), pow_mul, mul_comm ((2 : ℝ) ^ R)]
      have p : (0 : ℝ) ≤ 2 ^ R := pow_nonneg zero_le_two R
      exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg R) zero_le_one) this _) p)
        (pow_le_pow_right₀ r1 (Nat.le_add_right _ _)) (pow_nonneg (zero_le_one.trans r1) R) (mul_nonneg (pow_nonneg p _) p)
    · rw [Fintype.card_fin]
      exact w394621 w595790 hw
    · obtain ⟨m₀, rfl, h₀⟩ := coeff_rename_ne_zero _ _ _ hm
      rw [← IsHomogeneous.prod s (fun f => f) k hk h₀, Finsupp.weight_apply, Finsupp.weight_apply,
        Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
      rfl
  have eZ : ∀ a, v996760 (w982834 g r) D.θ 𝒢 a = w678417 g r M w R := fun a => Set.ext fun T => and_congr_right fun _ => by
    refine Set.forall_mem_range.trans (forall_congr' fun c => ?_)
    rw [aeval_rename, map_prod, prod_eq_zero_iff, show Sum.elim a (D.θ T) ∘ Sum.inr ∘ e.symm ∘ c = co M T ∘ c from
      _root_.funext fun i => by simp [d2]]
    simp only [w886459, and_assoc]
  refine ⟨w122194 e d2 _ ▸ eZ _ ▸ (A.w731071 pr F.w340002 Fin.elim0).v417229 subset_rfl, ?_⟩
  obtain ⟨ω, a1, a2, a3, w560602⟩ := z g M lv r ⊥ D _ w104601 0 (Nat.zero_le _) 𝒢 pr Fin.elim0 1 0
    ⟨⊥, {}, Fin.elim0, IntermediateField.finrank_bot.le, fun i => i.elim0, by simp [w642562.ht]⟩
  rw [eZ, show F.w357546 D.θ = F.w357546 (co M) from w122194 e d2 _] at a2 a3 w560602
  rw [w579519] at a1
  have h : ω ≤ E (700 * ((g + r) ^ 2 + 3)) R := by
    refine le_trans ?_ ((v791119 w595790 (Le.pow (Le.v952775 (a := 3)) (Le.v570375 (le_refl (E (600 * ((g + r) ^ 2 + 3) + 1) R))))).trans
      (w848451 (by omega) R))
    generalize E (600 * ((g + r) ^ 2 + 3) + 1) R = c at a1
    norm_num at a1
    exact_mod_cast a1
  exact ⟨a2, a3.trans h, fun W m => A.w992178.mono (w886097 e d2 (w560602 W m).1) h⟩

end w228282.w018871
