module
public import P.M23025
public import P.M02259
public import P.M33892
public import P.M94007
public import P.M88644
public import P.M35996
public import P.M61191

@[expose] public section

noncomputable section
namespace w387988.w430892.w698835.v861911
open NumberField Height Module MvPolynomial w439130.V.w618655 w439130.V.w874488.v798222

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : v861911 r p γ K)

theorem w595514 (hX : X.v724991 g) (a : X.U ⊕ X.T) : X.v812463 (X.index a) = X.v a := by
  have w573381 : X.v a ≠ 0 := hX.indep.ne_zero a
  rcases a with j | t
  · have hv' : X.W (.inl j) ≠ 0 := w573381
    simp [v812463, index, w870462.w335607, w870462.v958394, v, hv']
  · have hv' : X.W (.inr t) ≠ 0 := w573381
    simp [v812463, index, w870462.w335607, w870462.v958394, v, hv']

private theorem w298764 {τ C : Type} [CommRing C] {e e' : ℕ} {u : τ → C} {t : C} (he : e ≤ e')
    (ht : w854558 e u t) : w854558 e' u t := by
  obtain ⟨H, w152520, w954584, w757326⟩ := ht
  exact ⟨H, w152520, (w439130.V.w618655.w951798 _ τ e e' H H).1 he w954584, w757326⟩

private theorem w211533 {σ C : Type} [CommRing C] {e e' : ℕ} {t : σ → C} (he : e ≤ e')
    (ht : w536890 e t) : w536890 e' t := by
  obtain ⟨H, w152520, w954584, w757326⟩ := ht
  exact ⟨H, w152520, (w439130.V.w618655.w951798 _ σ e e' H H).1 he w954584, w757326⟩

private theorem w326829 {τ C : Type} [CommRing C] {e e' : ℕ} {w : τ → C} {t : C} (he : e ≤ e')
    (ht : w913216 e w t) : w913216 e' w t := by
  obtain ⟨a, b, ha, hb, w055743, hab⟩ := ht
  exact ⟨a, b, (w439130.V.w618655.w951798 _ τ e e' a a).1 he ha, (w439130.V.w618655.w951798 _ τ e e' b b).1 he hb, w055743, hab⟩

private theorem w864752 {P : w351061.Pair} {T : Fin P.n → Fin (P.M + 1)} {e e' : ℕ} (he : e ≤ e')
    (h : w260337 e P T) : w260337 e' P T :=
  ⟨h.1.trans he, h.2.1, fun b => w298764 he (h.2.2.1 b),
    fun j => (w439130.V.w618655.w951798 _ ℤ e e' (P.g j) (P.g j)).1 he (h.2.2.2 j)⟩

private theorem w832838 {τ τ' C : Type} [CommRing C] {e : ℕ} (y : τ → C) (σ : τ' ≃ τ) {t : C}
    (ht : w854558 e (y ∘ σ) t) : w854558 e y t := by
  obtain ⟨H, w152520, w954584, w757326⟩ := ht
  refine ⟨rename (Option.map σ) H, fun h0 => w152520 ?_, (w439130.V.w618655.w951798 _ (Option τ) e e H H).2.2.2.2.2.2.2.2.2.1 w954584 _, ?_⟩
  · exact rename_injective _ (Option.map_injective σ.injective) (h0.trans (map_zero _).symm)
  · have he : ((fun o : Option τ => o.elim t y) ∘ Option.map σ) = fun o => o.elim t (y ∘ σ) := by
      funext o
      rcases o with _ | i <;> rfl
    rw [aeval_rename, he, w757326]

private theorem w338276 {F : Type} [Field F] [NumberField F] {ι ι' : Type} [Finite ι] [Finite ι']
    (x : ι → F) (y : ι' → F) (σ : ι → ι') (h : ∀ i, x i ≠ 0 → x i = y (σ i)) : logHeight x ≤ logHeight y := by
  rw [logHeight_eq_logHeight_restrict_support x]
  have hx : (fun i : Function.support x => x i.val) = y ∘ (σ ∘ Subtype.val) := funext fun i => h i.1 i.2
  rw [hx]
  exact logHeight_comp_le _ _

private theorem w228978 {Y Φ x₀ A t a₁ S₁ S₂ d Hc w117315 L : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t) (w740289 : A * t * a₁ ≤ 1 / 2)
    (w597482 : 0 ≤ Y) (hY : Y ≤ A * (d + Hc + t * Φ)) (hΦ : Φ ≤ a₁ * Y + S₁ * L + S₂ * d + S₂ * Hc + w117315)
    (hx : x₀ ≤ Y) : x₀ ≤ 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + w117315)) := by
  have e1 := mul_le_mul_of_nonneg_left hΦ (mul_nonneg hA ht)
  have e2 : A * (d + Hc + t * Φ) = A * (d + Hc) + A * t * Φ := by ring
  have w694113 : A * t * (a₁ * Y + S₁ * L + S₂ * d + S₂ * Hc + w117315) =
      A * t * a₁ * Y + A * t * (S₁ * L + S₂ * d + S₂ * Hc + w117315) := by ring
  have key : A * t * a₁ * Y ≤ 1 / 2 * Y := mul_le_mul_of_nonneg_right w740289 w597482
  have w033666 : 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + w117315)) =
      2 * (A * (d + Hc) + A * t * (S₁ * L + S₂ * d + S₂ * Hc + w117315)) := by ring
  rw [w033666]
  linarith


private theorem v996365 {G : ℕ → ℕ} (hG : w767388 G) (g d t : ℕ) (ht : t ≤ g) :
    2 * G (G^[40] g) + 2 * G (G^[40] g) * t * (g + 3) ^ 3 ≤ G^[60] g ∧
      2 * G (G^[40] g) * d + 2 * G (G^[40] g) * t * G (G^[3] (G^[40] g) + d) +
        2 * G (G^[40] g) * t * (g + 3) ^ 3 * d ≤ G^[60] (g + d) := by
  obtain ⟨-, -, -, hmono, w252694, w619423, -⟩ := w439130.V.w618655.w174552 G hG
  have w081924 := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (w252694 i b x y hx hy).1
  have hmul := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (w252694 i b x y hx hy).2.1
  have w462571 := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (w252694 i b x y hx hy).2.2.1
  have w860779 := fun i b x y (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) => (w252694 i b x y hx hy).2.2.2.2.2
  have up : ∀ {x b : ℕ} (i j : ℕ), i ≤ j → x ≤ G^[i] b → x ≤ G^[j] b := fun i j hij hx =>
    hx.trans (hmono i j _ _ hij le_rfl)
  have hA : G (G^[40] g) = G^[41] g := (Function.iterate_succ_apply' G 40 g).symm
  have h3 : G^[3] (G^[40] g) = G^[43] g := (Function.iterate_add_apply G 3 40 g).symm
  rw [hA, h3]
  have small : ∀ (b : ℕ) (k : ℕ), k ≤ 3 → k ≤ G^[41] b := fun b k hk =>
    le_trans (by omega : k ≤ 10 ^ 9) ((w619423 b).trans (hmono 3 41 b b (by norm_num) le_rfl))
  constructor
  · have hb : g ≤ G^[41] g := hmono 0 41 g g (by norm_num) le_rfl
    have w402470 : 2 * G^[41] g ≤ G^[42] g := hmul 41 g _ _ (small g 2 (by norm_num)) le_rfl
    have hg3 : g + 3 ≤ G^[42] g := w081924 41 g _ _ hb (small g 3 le_rfl)
    have w814606 : (g + 3) ^ 3 ≤ G^[43] g := w462571 42 g _ _ hg3 (up 41 42 (by norm_num) (small g 3 le_rfl))
    have w175353 : 2 * G^[41] g * t ≤ G^[44] g :=
      hmul 43 g _ _ (up 42 43 (by norm_num) w402470) (up 41 43 (by norm_num) (ht.trans hb))
    have h4 : 2 * G^[41] g * t * (g + 3) ^ 3 ≤ G^[45] g := hmul 44 g _ _ w175353 (up 43 44 (by norm_num) w814606)
    have h5 : 2 * G^[41] g + 2 * G^[41] g * t * (g + 3) ^ 3 ≤ G^[46] g :=
      w081924 45 g _ _ (up 42 45 (by norm_num) w402470) h4
    exact up 46 60 (by norm_num) h5
  · set b := g + d
    have hgb : g ≤ b := Nat.le_add_right g d
    have hdb : d ≤ b := Nat.le_add_left d g
    have hb : b ≤ G^[41] b := hmono 0 41 b b (by norm_num) le_rfl
    have w914168 : G^[41] g ≤ G^[41] b := hmono 41 41 g b le_rfl hgb
    have w402470 : 2 * G^[41] g ≤ G^[42] b := hmul 41 b _ _ (small b 2 (by norm_num)) w914168
    have w027874 : 2 * G^[41] g * d ≤ G^[43] b := hmul 42 b _ _ w402470 (up 41 42 (by norm_num) (hdb.trans hb))
    have w175353 : 2 * G^[41] g * t ≤ G^[43] b := hmul 42 b _ _ w402470 (up 41 42 (by norm_num) ((ht.trans hgb).trans hb))
    have w954857 : G^[43] g + d ≤ G^[44] b :=
      w081924 43 b _ _ (hmono 43 43 g b le_rfl hgb) (up 41 43 (by norm_num) (hdb.trans hb))
    have w159343 : G (G^[43] g + d) ≤ G^[45] b := w860779 44 b _ _ w954857 w954857
    have w944431 : 2 * G^[41] g * t * G (G^[43] g + d) ≤ G^[46] b := hmul 45 b _ _ (up 43 45 (by norm_num) w175353) w159343
    have hg3 : g + 3 ≤ G^[42] b := w081924 41 b _ _ (hgb.trans hb) (small b 3 le_rfl)
    have w814606 : (g + 3) ^ 3 ≤ G^[43] b := w462571 42 b _ _ hg3 (up 41 42 (by norm_num) (small b 3 le_rfl))
    have w882881 : 2 * G^[41] g * t * (g + 3) ^ 3 ≤ G^[44] b := hmul 43 b _ _ w175353 w814606
    have w828013 : 2 * G^[41] g * t * (g + 3) ^ 3 * d ≤ G^[45] b :=
      hmul 44 b _ _ w882881 (up 41 44 (by norm_num) (hdb.trans hb))
    have w390162 : 2 * G^[41] g * d + 2 * G^[41] g * t * G (G^[43] g + d) ≤ G^[47] b :=
      w081924 46 b _ _ (up 43 46 (by norm_num) w027874) w944431
    have hS : 2 * G^[41] g * d + 2 * G^[41] g * t * G (G^[43] g + d) + 2 * G^[41] g * t * (g + 3) ^ 3 * d ≤
        G^[48] b := w081924 47 b _ _ w390162 (up 45 47 (by norm_num) w828013)
    exact up 48 60 (by norm_num) hS

private theorem w568239 {G : ℕ → ℕ} (hG : w767388 G) (g n c : ℕ) (hn : n ≤ g) (hc : c ≤ g) :
    G (G^[2] (G (G^[3] (G^[40] g)))) + G^[3] (G (G^[3] (G^[40] g)) + n) + c * 1 ≤ G^[60] g := by
  obtain ⟨-, -, -, hmono, w252694, -⟩ := w439130.V.w618655.w174552 G hG
  have w954857 : G^[3] (G^[40] g) = G^[43] g := (Function.iterate_add_apply G 3 40 g).symm
  have w360717 : G (G^[43] g) = G^[44] g := (Function.iterate_succ_apply' G 43 g).symm
  have w006114 : G^[2] (G^[44] g) = G^[46] g := (Function.iterate_add_apply G 2 44 g).symm
  have w212397 : G (G^[46] g) = G^[47] g := (Function.iterate_succ_apply' G 46 g).symm
  rw [w954857, w360717, w006114, w212397]
  have hn' : G^[44] g + n ≤ G^[45] g :=
    (w252694 44 g _ _ le_rfl (hn.trans (hmono 0 44 g g (by norm_num) le_rfl))).1
  have w310665 : G^[3] (G^[45] g) = G^[48] g := (Function.iterate_add_apply G 3 45 g).symm
  have w944431 : G^[3] (G^[44] g + n) ≤ G^[48] g := w310665 ▸ hmono 3 3 _ _ le_rfl hn'
  have w857782 : G^[47] g ≤ G^[48] g := hmono 47 48 g g (by norm_num) le_rfl
  have w224057 : G^[47] g + G^[3] (G^[44] g + n) ≤ G^[49] g := (w252694 48 g _ _ w857782 w944431).1
  have w828013 : c * 1 ≤ G^[49] g := by rw [mul_one]; exact hc.trans (hmono 0 49 g g (by norm_num) le_rfl)
  exact ((w252694 49 g _ _ w224057 w828013).1).trans (hmono 50 60 g g (by norm_num) le_rfl)

set_option maxHeartbeats 800000 in
theorem w723980 {G : ℕ → ℕ} (hG : w767388 G) (hT : v483322 G) (hX : X.v724991 g) :
    ∃ h : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, v992012 (G^[60] g) h ∧ aeval X.W h ≠ 0 ∧
      ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : Fin (r + 1) → F), w440010 X.W (Sum.elim c x) →
        aeval (Sum.elim c x) h ≠ 0 → ∀ V : Finset (FinitePlace F), (∀ u ∉ V, w142145 X.Λ u x) →
          logHeight x ≤ G^[60] g * (∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) +
            ∑ j, logHeight₁ (c j)) + G^[60] (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  obtain ⟨hL, -, w755951, -, -, -, -, w158879, w653367⟩ := hT
  obtain ⟨-, -, -, hmono, w252694, -⟩ := w439130.V.w618655.w174552 G hG
  obtain ⟨w107538, w197245⟩ := X.w875597 hX
  set e := Fintype.equivFin (X.U ⊕ X.T) with he
  set P := X.v908891 hX w107538 with hP
  set w886509 := X.w037091 hX w107538 with w806241
  set m := w336478 G g with hm
  set g₁ := G^[3] m with hg₁
  have w275716 : m ≤ g₁ := hmono 0 3 m m (by norm_num) le_rfl
  have hPx : ∀ i, P.x (w886509 i) = X.v (e.symm i) := fun i => X.w595514 hX _
  let B := {β : X.w263514 // w439130.V.w693344 (fun a => w107538 a) (X.v761929 β.1 β.2.1 β.2.2) ≠ 0}
  let u : B → Fin P.n → P.K := fun β => X.w446290 hX w107538 β.1.1 β.1.2.1 β.1.2.2
  have w382820 : Fintype.card B ≤ g₁ :=
    (Fintype.card_subtype_le _).trans ((X.w101087 hG hL hX w197245).trans w275716)
  obtain ⟨w080890, w682415, hframes⟩ := w653367 g₁ P w886509 B u (w864752 w275716 (X.w767781 hG hL hX w197245))
    (X.w296222 hX w197245) w382820 (fun β i => w326829 w275716 (X.w304035 hG hL hX w197245 _ _ _ i))
    (fun β => by simp only [u, P]; rw [X.w556653]; exact β.2)
  have w997670 : X.v124024 hX w107538 0 = 1 := rfl
  have w534622 : ∀ i : Fin P.n, X.v124024 hX w107538 i.succ =
      Sum.elim (fun j : X.U => X.W (.inl j)) (fun s : X.T => X.f (some s) / X.f none) (e.symm i) := fun i => rfl
  have hind : AlgebraicIndependent ℚ fun i : Fin P.n => X.v124024 hX w107538 i.succ / X.v124024 hX w107538 0 := by
    have h := (X.w377041 hX).comp e.symm e.symm.injective
    have w990265 : (fun i : Fin P.n => X.v124024 hX w107538 i.succ / X.v124024 hX w107538 0) =
        Sum.elim (fun j : X.U => X.W (.inl j)) (fun s : X.T => X.f (some s) / X.f none) ∘ e.symm := by
      funext i
      rw [w997670, div_one, w534622]
      rfl
    rw [w990265]
    exact h
  obtain ⟨w603763, qs, hps, w114966⟩ := w158879 m P w886509 (X.v124024 hX w107538) (X.w767781 hG hL hX w197245) hind
    (X.w329732 hG hL hX w197245)
  obtain ⟨Q, hQb, w463123, w779583⟩ := w870462.w864035 hG (G g₁) (Fin P.n)
  let ι : Fin P.n → γ ⊕ Fin (r + 1) := fun i => Sum.map Subtype.val Subtype.val (e.symm i)
  have w630827 : X.W ∘ ι = X.v ∘ e.symm := by
    funext i
    show X.W (Sum.map Subtype.val Subtype.val (e.symm i)) = X.v (e.symm i)
    generalize e.symm i = a
    rcases a with j | t <;> rfl
  let E : w198150 := ⟨K, X.U ⊕ X.T, X.v, hX.indep⟩
  set g₂ := G^[2] (G g₁) with hg₂
  have hgm : g ≤ m := hmono 0 40 g g (by norm_num) le_rfl
  have w567135 : g₁ ≤ G g₁ := hmono 0 1 g₁ g₁ (by norm_num) le_rfl
  have w681389 : G g₁ ≤ g₂ := hmono 0 2 (G g₁) (G g₁) (by norm_num) le_rfl
  have w560094 : g ≤ g₂ := hgm.trans (w275716.trans (w567135.trans w681389))
  have w179552 : Fintype.card (γ ⊕ Fin (r + 1)) ≤ g := by
    have := hX.card_le; simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have w380688 : Fintype.card (X.U ⊕ X.T) ≤ g := by
    have h1 : X.U.card ≤ Fintype.card γ := Finset.card_le_univ _
    have h2 : X.T.card ≤ r + 1 := (Finset.card_le_univ _).trans (by simp)
    have := hX.card_le
    simp only [Fintype.card_sum, Fintype.card_coe]; omega
  have w887369 : E.w889322 g₂ X.W :=
    ⟨w380688.trans w560094, w179552.trans w560094, fun l => w298764 w560094 (hX.size l)⟩
  have w794032 : Field.w133511 g₂ E.y (X.w193424 w107538 ∪ w080890) := by
    obtain ⟨w178548, w911488⟩ := X.w560547 hG hL hX w197245
    refine ⟨(Finset.card_union_le _ _).trans ?_, fun f hf => ?_⟩
    · have h1 : m + G g₁ ≤ G^[0 + 1] (G g₁) :=
        (w252694 0 (G g₁) _ _ (w275716.trans w567135) le_rfl).1
      exact (Nat.add_le_add w178548 w682415.1).trans (h1.trans (hmono 1 2 _ _ (by norm_num) le_rfl))
    · rcases Finset.mem_union.1 hf with hf | hf
      · exact w298764 ((w275716.trans w567135).trans w681389) (w911488 f hf)
      · have h1 := w682415.2 f hf
        have hx : P.x ∘ w886509 = X.v ∘ e.symm := funext hPx
        rw [hx] at h1
        exact w298764 w681389 (w832838 X.v e.symm h1)
  obtain ⟨h₀, w628162, w728721, w167635⟩ := w755951 E g₂ (γ ⊕ Fin (r + 1)) X.W (X.w193424 w107538 ∪ w080890) w887369 hX.w553629 w794032
  let N : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ := ∏ i ∈ Finset.univ.filter (fun i => X.W i ≠ 0), MvPolynomial.X i
  refine ⟨h₀ * rename ι Q * N, ?_, ?_, ?_⟩
  · have w669174 := (w439130.V.w618655.w951798 _ (γ ⊕ Fin (r + 1)) _ 0 Q Q).2.2.2.2.2.2.2.2.2.1 hQb ι
    have w285842 := ((w439130.V.w618655.w951798 (γ ⊕ Fin (r + 1)) (γ ⊕ Fin (r + 1)) 1 0 N N).2.2.2.2.2.2.2.2.2.2.2.2.1
      (Finset.univ.filter fun i => X.W i ≠ 0) (fun i => MvPolynomial.X i)
      fun i _ => (w439130.V.w618655.w951798 (γ ⊕ Fin (r + 1)) ℤ 1 0 N N).2.2.1 i).2
    have h1 := (w439130.V.w618655.w951798 (γ ⊕ Fin (r + 1)) ℤ _ _ h₀ (rename ι Q)).2.2.2.2.2.2.1 w628162 w669174
    have h2 := (w439130.V.w618655.w951798 (γ ⊕ Fin (r + 1)) ℤ _ _ (h₀ * rename ι Q) N).2.2.2.2.2.2.1 h1 w285842
    refine (w439130.V.w618655.w951798 (γ ⊕ Fin (r + 1)) ℤ _ _ _ N).1 ?_ h2
    have hc : (Finset.univ.filter fun i => X.W i ≠ 0).card ≤ g :=
      (Finset.card_le_univ _).trans w179552
    have hn : Fintype.card (Fin P.n) ≤ g := by rw [Fintype.card_fin]; exact w380688
    exact w568239 hG g _ _ hn hc
  · rw [map_mul, map_mul]
    refine mul_ne_zero (mul_ne_zero w728721 ?_) ?_
    · rw [aeval_rename, w630827]
      exact w779583 _ (hX.indep.comp e.symm e.symm.injective)
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun i hi => by simpa using (Finset.mem_filter.1 hi).2
  intro F _ _ c x hspec hh V hV
  rw [map_mul, map_mul] at hh
  have hh₀ : aeval (Sum.elim c x) h₀ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hh)
  have hQ : aeval (Sum.elim c x) (rename ι Q) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hh)
  have hN : aeval (Sum.elim c x) N ≠ 0 := right_ne_zero_of_mul hh
  have hnz : ∀ i, X.W i ≠ 0 → Sum.elim c x i ≠ 0 := fun i hi => by
    rw [map_prod] at hN
    simpa using Finset.prod_ne_zero_iff.1 hN i (by simp [hi])
  obtain ⟨z, w893298, w925840⟩ := w167635 F (Sum.elim c x) hspec hh₀
  have hA : ∀ i, X.W i ∈ z.A := fun i => (w925840 i).1
  have w107972 : ∀ i, z.val (X.W i) = Sum.elim c x i := fun i => (w925840 i).2
  have w161318 : ∀ f ∈ X.w193424 w107538, f ∈ z.A := fun f hf => w893298 f (Finset.mem_union_left _ hf)
  have w908940 : ∀ i, (X.W i)⁻¹ ∈ z.A := fun i => w161318 _ (by simp [w193424])
  have w817069 : ∀ β : X.w263514, w439130.V.w693344 (fun a => w107538 a) (X.v761929 β.1 β.2.1 β.2.2) ∈ z.A :=
    fun β => w161318 _ (by simp only [w193424, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]; tauto)
  have hfA : ∀ s, X.f s ∈ z.A := fun s => w161318 _ (by simp [w193424])
  have w794279 : (X.f none)⁻¹ ∈ z.A := w161318 _ (by simp [w193424])
  set fs : Option X.T → F := fun s => z.val (X.f s) with w365379
  set w957165 : X.w263514 → F := fun β => z.val (w439130.V.w693344 (fun a => w107538 a) (X.v761929 β.1 β.2.1 β.2.2))
    with w765860
  have hxo : x X.o = 1 := by rw [← X.w199855 z hA w908940 w107972, hX.w089682, v511997]
  have w080462 : ∀ l, x l ≠ 0 → X.v932159 l ≠ 0 := fun l hl h => hl (by rw [← X.w199855 z hA w908940 w107972, h, v767216])
  have hΛ : ∀ b, x b ≠ 0 → ∀ l ∈ X.Λ b, x l ≠ 0 := fun b hb l hl => by
    simpa using hnz (.inr l) ((hX.w667821 b (w080462 b hb)).1 l hl)
  have hc : ∀ j : X.U, c j ≠ 0 := fun j => by simpa using hnz (.inl j) (hX.indep.ne_zero (.inl j))
  have w596599 : fs none ≠ 0 := (v122144 z (hfA none) w794279 hX.w884789).2
  obtain ⟨a, w202979, w110581, w246939, w225198⟩ := X.w584027 hX.card_le hX.bounded c x hxo hΛ hc fs w596599 w957165
    (fun b hb ε s => X.w437119 z hA w908940 w107972 hX w197245 w817069 b hb ε s) V hV
  have hxA : ∀ i, P.x i ∈ z.A := fun i => by
    induction i using Fin.cases with
    | zero => exact one_mem _
    | succ k =>
      show w870462.v958394 X.W _ ∈ z.A
      unfold w870462.v958394
      split_ifs
      · exact one_mem _
      · exact hA _
  have w345259 : (fun i => z.val (P.x (w886509 i))) = fun i => Sum.elim c x (ι i) := by
    funext i
    rw [hPx i, ← w107972]
    congr 1
    exact (congrFun w630827 i).symm
  have w301734 : ¬ w536890 (G g₁) (fun i => z.val (P.x (w886509 i))) := by
    rw [w345259]
    exact w463123 _ (by rwa [aeval_rename] at hQ)
  have hframe := ((hframes F z fun f hf => w893298 f (Finset.mem_union_right _ hf)).resolve_left w301734)
  let a' : InfinitePlace F → B := fun v => ⟨a v, fun h0 => w110581 v (by simp only [w957165, h0, v767216])⟩
  let b' : FinitePlace F → B := fun w => ⟨w202979 w, fun h0 => w246939 w (by simp only [w957165, h0, v767216])⟩
  have w654999 : w439130.V.w449595 (fun β => z.val (P.w965591 (u β))) (fun β i => z.val (u β i)) a' b' =
      w439130.V.w449595 w957165 (fun β => X.w930586 c x β.1 β.2.1 β.2.2) a w202979 := by
    have hj : ∀ β : B, z.val (P.w965591 (u β)) = w957165 β.1 := fun β => by
      simp only [u, P, w957165]
      rw [X.w556653]
    have hex : ∀ (w : FinitePlace F) (β : B), (∃ i, w (z.val (u β i)) ≠ 1) ↔
        ∃ a, w (X.w930586 c x β.1.1 β.1.2.1 β.1.2.2 a) ≠ 1 := fun w β => by
      have hu : ∀ i, z.val (u β i) = X.w930586 c x β.1.1 β.1.2.1 β.1.2.2 (e.symm i) := fun i =>
        X.w851292 z hA w908940 w107972 _ _ _ _
      simp only [hu]
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨e.symm i, hi⟩
      · rintro ⟨a, ha⟩
        exact ⟨e a, by rw [Equiv.symm_apply_apply]; exact ha⟩
    unfold w439130.V.w449595
    congr 1
    · exact Finset.sum_congr rfl fun v _ => by beta_reduce; rw [hj]
    · refine finsum_congr fun w => ?_
      beta_reduce
      rw [hj]
      by_cases hw : ∃ i, w (z.val (u (b' w) i)) ≠ 1
      · rw [if_pos hw, if_pos ((hex w (b' w)).1 hw)]
      · rw [if_neg hw, if_neg fun h => hw ((hex w (b' w)).2 h)]
  have h1 : w439130.V.w449595 w957165 (fun β => X.w930586 c x β.1 β.2.1 β.2.2) a w202979 ≤
      1 / ((g₁ : ℝ) + 1) * logHeight (fun i => z.val (P.x i)) +
        G (g₁ + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) :=
    w654999.symm.trans_le (hframe a' b')
  have w010392 : w440010 P.x (fun i => z.val (P.x i)) := fun f hf => by
    exact (w921950 z P.x hxA f).2.symm.trans ((congrArg z.val hf).trans (v767216 z))
  have w128306 : ¬ w536890 (G m) ((fun i => z.val (P.x i)) ∘ w886509) := fun hex =>
    w301734 (w211533 (hG.1 w275716) hex)
  have h2 := (w114966 F (fun i => z.val (P.x i)) w010392).resolve_left w128306
  have w267367 : ∀ i, X.v124024 hX w107538 i ∈ z.A := fun i => by
    induction i using Fin.cases with
    | zero => exact one_mem _
    | succ k =>
      rw [w534622]
      generalize e.symm k = a
      rcases a with j | t
      · exact hA _
      · show X.f (some t) / X.f none ∈ z.A
        rw [div_eq_mul_inv]
        exact mul_mem (hfA _) w794279
  have hqs : qs ∈ z.A := by
    have h : qs = aeval P.x (w603763 0) := (mul_one qs).symm.trans (hps 0).2
    rw [h]
    exact (w921950 z P.x hxA _).1
  have w872027 : (fun i => aeval (fun i => z.val (P.x i)) (w603763 i)) = z.val qs • fun i => z.val (X.v124024 hX w107538 i) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← v939105 z hqs (w267367 i)]
    exact (w921950 z P.x hxA _).2.symm.trans (congrArg z.val (hps i).2.symm)
  have w954112 : logHeight (fun i => aeval (fun i => z.val (P.x i)) (w603763 i)) ≤
      logHeight fun i => z.val (X.v124024 hX w107538 i) := by
    rw [w872027]
    by_cases w190203 : z.val qs = 0
    · rw [w190203, zero_smul, logHeight_zero]
      exact logHeight_nonneg _
    · rw [logHeight_smul_eq_logHeight _ w190203]
  have hk : ∀ k : Fin P.n, logHeight₁ (z.val (X.v124024 hX w107538 k.succ)) =
      Sum.elim (fun j : X.U => logHeight₁ (c j)) (fun t : X.T => logHeight₁ (fs (some t) / fs none)) (e.symm k) := by
    intro k
    rw [w534622]
    generalize e.symm k = a
    rcases a with j | t
    · exact congrArg logHeight₁ (w107972 (.inl j))
    · show logHeight₁ (z.val (X.f (some t) / X.f none)) = logHeight₁ (fs (some t) / fs none)
      rw [div_eq_mul_inv, v939105 z (hfA _) w794279, (v122144 z (hfA none) w794279 hX.w884789).1, ← div_eq_mul_inv]
  have hsum : logHeight (fun i => z.val (X.v124024 hX w107538 i)) ≤
      ∑ j, logHeight₁ (c j) + (X.T.card : ℝ) * logHeight fs := by
    refine (w439130.V.w159965.w243799 _).trans ?_
    have w890153 : ∑ k : Fin P.n, Sum.elim (fun j : X.U => logHeight₁ (c j))
        (fun t : X.T => logHeight₁ (fs (some t) / fs none)) (e.symm k) =
        ∑ a : X.U ⊕ X.T, Sum.elim (fun j : X.U => logHeight₁ (c j))
          (fun t : X.T => logHeight₁ (fs (some t) / fs none)) a := e.symm.sum_comp _
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun k _ => hk k, w890153, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h0 : logHeight₁ (z.val (X.v124024 hX w107538 0)) = 0 :=
      (congrArg logHeight₁ (v511997 z)).trans logHeight₁_one
    rw [h0, zero_add]
    gcongr
    · rw [Finset.sum_coe_sort X.U fun j => logHeight₁ (c j)]
      exact Finset.sum_le_univ_sum_of_nonneg fun j => zero_le_logHeight₁ _
    · have hle : ∀ t : X.T, logHeight₁ (fs (some t) / fs none) ≤ logHeight fs := fun t => by
        rw [logHeight₁_div_eq_logHeight]
        have w009678 : (![fs (some t), fs none] : Fin 2 → F) = fs ∘ ![some t, none] := by
          funext i
          fin_cases i <;> rfl
        rw [w009678]
        exact logHeight_comp_le _ _
      refine (Finset.sum_le_sum fun t _ => hle t).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hxy : logHeight x ≤ logHeight fun i => z.val (P.x i) := by
    refine w338276 x _ (fun l => (Fintype.equivFin (γ ⊕ Fin (r + 1)) (.inr l)).succ) fun l hl => ?_
    have hW : X.W (.inr l) ≠ 0 := w080462 l hl
    show x l = z.val (X.v812463 ((Fintype.equivFin (γ ⊕ Fin (r + 1))) (Sum.inr l)).succ)
    simp only [v812463, w870462.w335607, Fin.cons_succ, Equiv.symm_apply_apply,
      w870462.v958394, if_neg hW]
    rw [w107972]
    rfl
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  set L : ℝ := 1 + Real.log |(discr F : ℝ)| with w842274
  set Hc : ℝ := ∑ j, logHeight₁ (c j) with w069535
  set w117315 : ℝ := ∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) with hVs
  set Y : ℝ := logHeight fun i => z.val (P.x i) with w850221
  set Φ : ℝ := logHeight fs with w149044
  set A : ℝ := (G m : ℝ) with w948971
  set t : ℝ := (X.T.card : ℝ) with w709570
  set S₁ : ℝ := (G (g₁ + finrank ℚ F) : ℝ) with hS₁
  set S₂ : ℝ := ((g : ℝ) + 3) ^ 3 with hS₂
  have w579870 : 0 ≤ d := Nat.cast_nonneg _
  have w831488 : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have w534096 : 0 ≤ Hc := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have w323029 : 0 ≤ w117315 := Finset.sum_nonneg fun u _ => Real.log_natCast_nonneg _
  have w671926 : 0 ≤ A := Nat.cast_nonneg _
  have w846707 : 0 ≤ t := Nat.cast_nonneg _
  have w385948 : 1 ≤ S₂ := one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have hY : Y ≤ A * (d + Hc + t * Φ) := by
    have h3 := w954112.trans hsum
    calc Y ≤ A * (d + logHeight (fun i => aeval (fun i => z.val (P.x i)) (w603763 i))) := h2
      _ ≤ A * (d + (Hc + t * Φ)) := by gcongr
      _ = A * (d + Hc + t * Φ) := by ring
  have hΦ : Φ ≤ 1 / ((g₁ : ℝ) + 1) * Y + S₁ * L + S₂ * d + S₂ * Hc + w117315 := by
    have hsq : ((g : ℝ) + 3) ^ 2 * Hc ≤ S₂ * Hc :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
        (by norm_num)) w534096
    linarith [w225198, h1]
  have w137398 : X.T.card ≤ G m := by
    have h1 : X.T.card ≤ r + 1 := (Finset.card_le_univ _).trans (by simp)
    have h2' : r + 1 ≤ g := by have := hX.card_le; omega
    have h3 : g ≤ m := hmono 0 40 g g (by norm_num) le_rfl
    have h4 : m ≤ G m := hmono 0 1 m m (by norm_num) le_rfl
    omega
  have w083233 : 2 * G m * X.T.card ≤ g₁ := by
    have w723505 : G m ≤ G^[1] m := le_rfl
    have w271595 := (w252694 1 m _ _ w723505 w723505).1
    have w209487 : G m ≤ G^[2] m := hmono 1 2 m m (by norm_num) le_rfl
    have h3 := (w252694 2 m _ _ w271595 w209487).2.1
    calc 2 * G m * X.T.card ≤ (G m + G m) * G m := by rw [two_mul]; exact Nat.mul_le_mul_left _ w137398
      _ ≤ G^[2 + 1] m := h3
  have w740289 : A * t * (1 / ((g₁ : ℝ) + 1)) ≤ 1 / 2 := by
    have hc : (2 : ℝ) * A * t ≤ (g₁ : ℝ) + 1 := by
      have : ((2 * G m * X.T.card : ℕ) : ℝ) ≤ g₁ := by exact_mod_cast w083233
      push_cast at this
      linarith
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hab := w228978 w671926 w846707 w740289 (logHeight_nonneg _) hY hΦ hxy
  obtain ⟨w821773, w221389⟩ := v996365 hG g (finrank ℚ F) X.T.card (by
    have h1 : X.T.card ≤ r + 1 := (Finset.card_le_univ _).trans (by simp)
    have := hX.card_le; omega)
  have w281544 : 2 * A + 2 * A * t * S₂ ≤ (G^[60] g : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 w821773
    push_cast at this
    simpa [w948971, w709570, hS₂, hm, w336478] using this
  have w644203 : 2 * A * d + 2 * A * t * S₁ + 2 * A * t * S₂ * d ≤ (G^[60] (g + finrank ℚ F) : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 w221389
    push_cast at this
    simpa [w948971, w709570, hS₂, hS₁, hd, hm, hg₁, w336478] using this
  have e1 : 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + w117315)) =
      (2 * A + 2 * A * t * S₂) * Hc + 2 * A * t * w117315 + (2 * A * d + 2 * A * t * S₂ * d) + 2 * A * t * S₁ * L := by
    ring
  have w456038 : 2 * A * t * w117315 ≤ (2 * A + 2 * A * t * S₂) * w117315 := by
    have w175353 : 0 ≤ 2 * A * t := mul_nonneg (mul_nonneg (by norm_num) w671926) w846707
    have hle : 2 * A * t * 1 ≤ 2 * A * t * S₂ := mul_le_mul_of_nonneg_left w385948 w175353
    have : 2 * A * t ≤ 2 * A + 2 * A * t * S₂ := by linarith
    exact mul_le_mul_of_nonneg_right this w323029
  have w475049 : 2 * A * d + 2 * A * t * S₂ * d ≤ (2 * A * d + 2 * A * t * S₂ * d) * L :=
    le_mul_of_one_le_right (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) w671926) w579870)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) w671926) w846707) (by linarith)) w579870)) w831488
  have w303567 : (2 * A + 2 * A * t * S₂) * (w117315 + Hc) ≤ (G^[60] g : ℝ) * (w117315 + Hc) :=
    mul_le_mul_of_nonneg_right w281544 (add_nonneg w323029 w534096)
  have w824431 : (2 * A * d + 2 * A * t * S₁ + 2 * A * t * S₂ * d) * L ≤ (G^[60] (g + finrank ℚ F) : ℝ) * L :=
    mul_le_mul_of_nonneg_right w644203 (by linarith)
  calc logHeight x ≤ 2 * A * (d + Hc + t * (S₁ * L + S₂ * d + S₂ * Hc + w117315)) := hab
    _ ≤ (G^[60] g : ℝ) * (w117315 + Hc) + (G^[60] (g + finrank ℚ F) : ℝ) * L := by
      have e2 : (2 * A + 2 * A * t * S₂) * (w117315 + Hc) = (2 * A + 2 * A * t * S₂) * Hc + (2 * A + 2 * A * t * S₂) * w117315 := by
        ring
      have w694113 : (2 * A * d + 2 * A * t * S₁ + 2 * A * t * S₂ * d) * L =
          (2 * A * d + 2 * A * t * S₂ * d) * L + 2 * A * t * S₁ * L := by
        ring
      rw [e1]
      linarith [w456038, w475049, w303567, w824431, e2, w694113]

end w387988.w430892.w698835.v861911
