import P.M28939
import P.M45964

set_option autoImplicit false
noncomputable section
namespace w056784.A
open w810138 MvPolynomial w299695 w299695.U.w980537

section
variable {K : Type} [Field K] [Algebra K ℂ] {σ : Type} [Fintype σ]
theorem v563462 {P : MvPolynomial σ K} {k : ℕ} (h : P.IsHomogeneous k) (t : ℂ) (x : σ → ℂ) :
    aeval (t • x) P = t ^ k * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = k := by
    rw [← h (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]; ring
theorem v998217 {S : Set ℂ} {x : σ → ℂ} (hx : ∀ i, x i ∈ S) {P : MvPolynomial σ K} {e : ℕ} (h : P.totalDegree ≤ e) :
    aeval x P ∈ Submodule.span K (insert 1 S) ^ e := by
  have h1 : (1 : ℂ) ∈ Submodule.span K (insert 1 S) := Submodule.subset_span (.inl rfl)
  rw [aeval_def, eval₂_eq']
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have h2 : ∑ i, d i ≤ e := by
    have := (le_totalDegree hd).trans h
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h2
  clear h h2
  rw [pow_add, ← mul_one (∏ i, _), ← Finset.prod_pow_eq_pow_sum]
  refine Submodule.mul_mem_mul ?_ (by simpa using Submodule.pow_mem_pow _ h1 n)
  classical
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => simpa using Submodule.one_le.1 le_rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.subset_span (.inr (hx a))) _) ih
theorem w672255 {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) (y : ℂ) (x : Fin n → ℂ) :
    aeval (Fin.cons y x : Fin (n + 1) → ℂ) P = (finSuccEquiv K n P).eval₂ (aeval x : MvPolynomial (Fin n) K →ₐ[K] ℂ) y := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]
theorem w620844 {n : ℕ} (P : MvPolynomial (Fin (n + 1)) K) (k : ℕ) :
    ((finSuccEquiv K n P).coeff k).totalDegree ≤ P.totalDegree := by
  by_cases h : (finSuccEquiv K n P).coeff k = 0
  · simp [h]
  · exact (Nat.le_add_right _ k).trans (totalDegree_coeff_finSuccEquiv_add_le P k h)
end

theorem lift {σ : Type} (K : Subfield ℂ) {P : MvPolynomial σ ℂ} {k : ℕ} (h : ∀ m, P.coeff m ∈ K) (hk : P.IsHomogeneous k) :
    ∃ P' : MvPolynomial σ K, P'.IsHomogeneous k ∧ (P' = 0 → P = 0) ∧ ∀ x : σ → ℂ, aeval x P' = eval x P := by
  classical
  have e : map (algebraMap K ℂ) (∑ m ∈ P.support, monomial m (⟨P.coeff m, h m⟩ : K)) = P := by
    rw [map_sum]; conv_rhs => rw [P.as_sum]
    exact Finset.sum_congr rfl fun m _ => map_monomial _ _ _
  refine ⟨_, IsHomogeneous.of_map (algebraMap K ℂ).injective (e.symm ▸ hk), fun h0 => by rw [← e, h0, map_zero], fun x => ?_⟩
  rw [aeval_def, ← eval_map, e]


variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}
def w219224 (n : ℕ) : ℕ := 2 ^ ((n + 5) * (n + 1)) * (n + 1) ^ 2
theorem w836429 (n : ℕ) : 32 * (n + 1) ^ 2 ≤ w219224 n :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (show 5 ≤ _ by nlinarith))
omit [Fintype κ] in
theorem w992178.mono {w ω ω' : ℕ} {W : Set A} (h : w992178 θ w ω W) (l : ω ≤ ω') : w992178 θ w ω' W := fun c =>
  let ⟨P, a, ⟨⟨k, b, d⟩, e⟩, f⟩ := h c; ⟨P, a, ⟨⟨k, b.trans l, d⟩, e⟩, f⟩
omit [Fintype κ] in
theorem w281881 {ω ω' : ℕ} {W : Set A} (h : w981314 Y θ Set.univ ω W) (l : ω ≤ ω') : w981314 Y θ Set.univ ω' W :=
  let ⟨𝒢, a, b⟩ := h; ⟨𝒢, fun P hP => let ⟨⟨k, c, d⟩, e⟩ := a P hP; ⟨⟨k, c.trans l, d⟩, e⟩, b⟩
omit [Fintype κ] in
theorem w767070 {ω : ℕ} {W W' : Set A} (h : w981314 Y θ Set.univ ω W) (h' : w981314 Y θ Set.univ ω W') :
    w981314 Y θ Set.univ ω (W ∩ W') := by
  obtain ⟨𝒢, a, rfl⟩ := h
  obtain ⟨𝒢', b, rfl⟩ := h'
  exact ⟨𝒢 ∪ 𝒢', fun P hP => hP.elim (a P) (b P), Set.ext fun τ =>
    ⟨fun h => ⟨h.1.1, fun P hP => hP.elim (h.1.2 P) (h.2.2 P)⟩,
      fun h => ⟨⟨h.1, fun P hP => h.2 P (.inl hP)⟩, h.1, fun P hP => h.2 P (.inr hP)⟩⟩⟩

theorem w641216 (fx : w409063) (w097175 : F.v827334 Y θ 𝒯) {W : Set A} (hW : F.w989219 Y (F.w357546 θ) W) {ω : ℕ}
    (hω : Fintype.card κ + 2 ≤ ω) (hd : w992178 θ (F.dim Y (F.w357546 θ) W) ω W) {y : κ → ℂ} (w253539 : y ≠ 0)
    (h : ∀ P, w042895 Set.univ (ω ^ w219224 (Fintype.card κ)) P → (∀ τ ∈ W, eval (θ τ) P = 0) → aeval y P = 0)
    {f : MvPolynomial κ ℂ} {d : ℕ} (hf : f.IsHomogeneous d) (f1 : ∀ τ ∈ W, eval (θ τ) f = 0) : aeval y f = 0 := by
  classical
  obtain ⟨τ₀, h₀⟩ := hW.2.1
  have sub : W ⊆ Y := by obtain ⟨T, -, e⟩ := hW.1; rw [e]; exact Set.sep_subset _ _
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (w097175.ne τ₀ (sub h₀))
  obtain ⟨pr, hz, -⟩ := ((fx.w227671 _ _ _ _ _ w097175).2 c₀).1 W hW ⟨τ₀, h₀, hc⟩
  have w377185 : F.dim Y (F.w357546 θ) W = _ := (fx.w602140 _ _ _ _ _ w097175).2 W c₀ hW ⟨τ₀, h₀, hc⟩
  obtain ⟨a1, a2, -⟩ := fx.w294458 _ _ pr
  obtain ⟨j, hj⟩ := (a1 _).1 w377185.le
  rw [← w377185] at a2
  have mem : ∀ P, (∀ τ ∈ W, θ τ c₀ ≠ 0 → aeval (F.v343061 θ c₀ τ) P = 0) → P ∈ F.w255389 θ c₀ W :=
    fun P h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, a, rfl⟩; exact h τ a.1 a.2)
  have w085608 := w822678 hf c₀ f1
  generalize F.w255389 θ c₀ W = 𝔭 at pr hz hj mem w085608
  generalize F.dim Y (F.w357546 θ) W = w at j hj a2 hd
  have ev : ∀ P, aeval (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) P = 0 ↔ P ∈ 𝔭 := fun P => by
    rw [← comp_aeval_apply, aeval_X_left_apply]; exact Ideal.Quotient.eq_zero_iff_mem
  refine by_contra fun w971534 => ?_
  let e : Fin (w + 2) ≃ Option (Option (Fin w)) := (_root_.finSuccEquiv _).trans (_root_.finSuccEquiv w).optionCongr
  obtain ⟨n, n1, f', w747348, w583709, w462446⟩ := w299695.X.w249050 (k := ℂ) (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) (fun o => o.elim c₀ j)
    (Ideal.Quotient.eq.2 (mem _ fun τ _ a => by simp [F.v343061, a]))
    (fun P a => hj P ((ev _).1 (by rw [aeval_rename]; exact a))) (b := ω) (by omega)
    (fun a => by
      obtain ⟨P, p2, ⟨⟨m, m1, w066881⟩, -⟩, w182631⟩ := hd fun i => (e i).elim a fun o => o.elim c₀ j
      refine ⟨m, m1, rename e P,
        (map_ne_zero_iff _ (rename_injective _ e.injective)).2 p2, w066881.rename_isHomogeneous, ?_⟩
      have := (ev _).2 (mem (rename (fun i => (e i).elim a fun o => o.elim c₀ j) P) fun τ a1 _ => by
        have := w299695.X.w835049 w066881 (θ τ c₀)⁻¹ (θ τ ∘ fun i => (e i).elim a fun o => o.elim c₀ j)
        rw [show aeval (θ τ ∘ _) P = 0 from w182631 τ a1, mul_zero] at this
        rw [aeval_rename, ← this]; congr 2; ext i; exact div_eq_inv_mul _ _)
      rw [aeval_rename] at this ⊢
      exact this) w253539 hf ((ev f).2 w085608) w971534

  refine w462446 (h f' ⟨⟨n, n1.trans ?_, w747348⟩, fun _ => trivial⟩ fun τ hτ => (hz.ge hτ).2 f' ((ev f').1 w583709) n w747348)
  have k := w836429 (Fintype.card κ)
  generalize Fintype.card κ = N at *
  have h5 : (w + 1 + 1) * ((w + 1 + 1) * 1) * (N * ω) + 1 ≤ ω ^ 5 :=
    calc _ ≤ ω * (ω * 1) * (ω * ω) + 1 := by gcongr <;> omega
      _ ≤ ω ^ 4 * 2 := by have := Nat.pow_pos (n := 4) (show 0 < ω by omega); nlinarith
      _ ≤ ω ^ 4 * ω := by gcongr; omega
  calc _ ≤ ω * (ω ^ N * (ω ^ 5) ^ (N + 1)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left h5 _).trans (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (by omega))))
    _ = ω ^ (6 * (N + 1)) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem w145985 (fx : w409063) (w097175 : F.v827334 Y θ 𝒯) {W : Set A} (hW : F.w989219 Y (F.w357546 θ) W) {ω : ℕ}
    (hω : Fintype.card κ + 2 ≤ ω) (hd : w992178 θ (F.dim Y (F.w357546 θ) W) ω W) : w981314 Y θ Set.univ (ω ^ w219224 (Fintype.card κ)) W := by
  obtain ⟨T, t1, t2⟩ := hW.1
  refine ⟨{P | w042895 Set.univ (ω ^ w219224 (Fintype.card κ)) P ∧ ∀ τ ∈ W, eval (θ τ) P = 0}, fun P h => h.1,
    Set.Subset.antisymm (fun τ h => ⟨(t2.le h).1, fun P p => p.2 τ h⟩) fun τ h => t2.ge ⟨h.1, fun f hf => ?_⟩⟩
  obtain ⟨k, P, a, -, rfl⟩ := t1 hf
  exact w641216 fx w097175 hW hω hd (w097175.ne τ h.1) (fun Q b c => h.2 Q ⟨b, c⟩) a fun σ s => (t2.le s).2 _ hf

theorem w699329 (fx : w409063) (w097175 : F.v827334 Y θ 𝒯) (hW : F.w989219 Y (F.w357546 θ) Y) {ω : ℕ} (hω : Fintype.card κ + 2 ≤ ω)
    (hd : w992178 θ (F.dim Y (F.w357546 θ) Y) ω Y) : w273579 Y θ 𝒯 (ω ^ w219224 (Fintype.card κ)) := fun c₀ => by
  refine ⟨insert (X c₀ - 1) {P | w042895 Set.univ (ω ^ w219224 (Fintype.card κ)) P ∧ ∀ τ ∈ Y, eval (θ τ) P = 0}, ?_,
    fun T hT x a b => ?_⟩
  · rintro f (rfl | ⟨⟨⟨k, w456038, w475049⟩, -⟩, h⟩)
    · refine ⟨(totalDegree_sub _ _).trans (by simpa using Nat.one_le_pow (w219224 (Fintype.card κ)) ω (by omega)), ?_⟩
      rintro _ ⟨τ, hτ, rfl⟩
      simp [F.v343061, hτ.2]
    · exact ⟨w475049.totalDegree_le.trans w456038, w822678 w475049 c₀ h⟩
  · have x1 : x c₀ = 1 := by simpa [sub_eq_zero] using a _ (.inl rfl)
    have x0 : x ≠ 0 := fun h => by simp [h] at x1
    obtain ⟨τ, hτ, s, -, rfl⟩ := w097175.image x x0 ⟨T, hT, b⟩ fun k P p1 p2 =>
      w641216 fx w097175 hW hω hd x0 (fun Q b c => a Q (.inr ⟨b, c⟩)) p1 p2
    have h0 : θ τ c₀ ≠ 0 := fun h => by simp [h] at x1
    refine ⟨τ, hτ, h0, _root_.funext fun c => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul] at x1 ⊢
    rw [F.v343061, div_eq_iff h0]; linear_combination (-θ τ c) * x1

abbrev w686899 (Y : Set A) (θ : A → κ → ℂ) (V W : Set A) : Prop := Maximal (fun W => F.w989219 Y (F.w357546 θ) W ∧ W ⊆ V) W

theorem w956071 (fx : w409063) (hM : F.v827334 Y θ 𝒯) {b δ : ℕ} (hE : w273579 Y θ 𝒯 b) (hb : b + 1 ≤ δ) (hn : Fintype.card κ + 2 ≤ δ)
    {V : Set A} (hV : w981314 Y θ Set.univ δ V) : {W | w686899 Y θ V W}.ncard ≤ δ ^ w219224 (Fintype.card κ) ∧
      ∀ W, w686899 Y θ V W → w992178 θ (F.dim Y (F.w357546 θ) W) (δ ^ w219224 (Fintype.card κ)) W := by
  obtain ⟨𝒢, g1, hV⟩ := hV
  have e := Fintype.equivFin κ
  generalize Fintype.card κ = n at e hn ⊢
  have sY : ∀ W, w686899 Y θ V W → W ⊆ Y := fun W h τ t => (hV.le (h.1.2 t)).1
  choose! q w087246 w105579 w358612 using fun W (h : w686899 Y θ V W) => v439092 fx hM e h.1.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ d → 1 ≤ d → (∀ W, w686899 Y θ V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ d ∧ (∀ F ∈ Fs, w510821.w662836 ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) d
        Finset.univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | w686899 Y θ V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 w560602 =>
    ⟨{G}, (Finset.card_singleton G).trans_le a3, fun F hF => by
      rw [Finset.mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, Finset.subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, Finset.mem_singleton_self G, w560602 W h l⟩⟩
  obtain ⟨-, t2, w823203⟩ := w510821.w423606 (w510821.w091492 w510821.w175995 w510821.w452618) n δ ⊤ (fun x => x)
    (q '' {W | w686899 Y θ V W}) (by omega) (by omega) monotone_id (fun _ => le_rfl) (Set.forall_mem_image.2 w087246)
    fun d p hd hp hR => by
      by_cases ex : ∃ W, w686899 Y θ V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (Finset.notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W, h, l⟩ := ex
      obtain ⟨τ, hτ⟩ := h.1.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, -⟩ := v272779 fx hM hE (show b + 1 ≤ d by omega) e hp hR hτ (sY _ h hτ) l.le (w358612 _ h)
      · exact one G a1 a2 (by omega) fun W h l => a3 _ W (sY W h) (w105579 W h) (w358612 W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · have c1 : W ⊆ V' := w612424 v1.1 h.1.1.1 fun Q k a b => (w358612 W h Q k a).1 (l.le ((v2 Q k a).2 b))
        have c2 : V' ⊆ W := h.2 ⟨v1, fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => by
          obtain ⟨⟨k, -, w475049⟩, -⟩ := g1 P a
          exact (v2 P k w475049).1 (c P a) σ s⟩⟩ c1
        exact absurd (w741303 (w105579 W h) (w358612 W h) (c1.antisymm c2 ▸ v2)) l.not_ge
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, w456038, w475049⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (w475049.totalDegree_le.trans (by omega)))
          (by omega) fun W h _ => (w358612 W h P k w475049).2 fun σ s => (hV.le (h.1.2 s)).2 P a
  have eq : ∀ {W W' r}, F.w989219 Y (F.w357546 θ) W → F.w989219 Y (F.w357546 θ) W' → v753664 θ e r W → v753664 θ e r W' → W = W' :=
    fun a b c d => (w612424 b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (w612424 a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | w686899 Y θ V W} := fun W h W' h' z => eq h.1.1 h'.1.1 (w358612 W h) (z ▸ w358612 W' h')
  have u : ((fun e => e ^ 2 ^ (n + 5))^[n + 1] δ) ^ (n + 1) ^ 2 = δ ^ w219224 n := by
    rw [pow_iterate, ← pow_mul, ← pow_mul, w219224]
  have w780697 : δ ≤ δ ^ w219224 n := Nat.le_self_pow (by unfold w219224; positivity) _
  refine ⟨(inj.ncard_image.ge.trans t2).trans u.le, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := v272779 fx hM hE (hb.trans w780697) e (w087246 W h) (w510821.R.w744359
    ((Nat.le_self_pow (by positivity) _).trans u.le) (w823203 _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (w358612 W h)
  · exact absurd (a3 _ W (sY W h) (w105579 W h) (w358612 W h) le_rfl) a1
  · obtain rfl := eq h.1.1 v1 (w358612 W h) v2
    intro c
    obtain ⟨e', P, p1, p2, ⟨⟨k, w456038, w475049⟩, w042049⟩, w182631⟩ := v3 c
    exact ⟨P, p2, ⟨⟨k, w456038.trans (Nat.cast_le.1 p1), w475049⟩, w042049⟩, w182631⟩

end w056784.A
