module
public import P.M62515
public import P.M12240
public import P.M31915
public import P.M52448
public import P.M47618
import P.M43385
import P.M71365
import P.M16151

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

namespace w618655
open w439130.V.w618655 w052406

variable {r : ℕ} {B : Finset (Fin (r + 1))}

open Classical in
theorem w844510 {G : ℕ → ℕ} (hG : w767388 G) (w947525 : v074912.v602443 G) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {deg : ι → ℕ} (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : w352902 ρ)
    (w270241 : w605312 g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ}
    (hs : (w809924 θ qs).IsHomogeneous e) {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} (w240261 : aeval z (w809924 θ qs) ≠ 0) {o : Fin (r + 1)}
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0)
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (w473844 : w870827 G θ ρ μ qs e z o B m₀)
    (w432456 : Field.w921464 G) :
    ∃ (N : ℕ) (𝒢 : Finset w473844.Z.K) (S : Finset k) (R : ℕ), 0 < N ∧ N ≤ G^[8] w473844.m ∧
      R ≤ G^[11] w473844.m ∧ S.card ≤ G^[11] w473844.m ∧
      (∀ c ∈ S, ∃ p : MvPolynomial Unit ℤ,
        p ≠ 0 ∧ v992012 (G^[11] w473844.m) p ∧ aeval (fun _ => c) p = 0) ∧
      Field.w133511 (G^[11] w473844.m) (fun t : w473844.T => w473844.w t) 𝒢 ∧
      ∀ φ : w439130.V.v294081 w473844.Z.K F, w473844.Z.w794513 𝒢 z φ →
      (∀ i, w473844.w i ∈ φ.A ∧ φ.val (w473844.w i) = w034303 θ qs e z o i) →
        (fun I => φ.val (w473844.Z.v015178 (w577855 w473844.Z ω) I)) ≠ 0 ∧
        ∀ (v : AbsoluteValue F ℝ) (b : Fin (r + 1)), (∀ b', v (z b') ≤ v (z b)) →
          (e : ℝ) * Real.log (⨆ l, v (z l / z o)) +
              N * Real.log (⨆ I, v (φ.val (w473844.Z.v015178 (w577855 w473844.Z ω) I))) -
              Real.log (v (aeval (fun l => z l / z o) (w809924 θ qs))) ≤
            N * Real.log (w245940 w473844.Z ω (aeval w473844.Z.ξ (w809924 θ qs)) e φ v b) +
              Real.log ((if IsNonarchimedean v then 1 else (R : ℝ)) *
                max 1 (⨆ c : S, v (algebraMap k F c))) := by
  have hgm : g < w473844.m := (hG.v269580 g).trans_le (hm₀.trans w473844.w400744)
  have hr : r + 1 ≤ w473844.m := w270241.w849612.trans hgm.le
  have w695476 : ω.g ≤ w473844.m := w270241.w073333.trans hgm.le
  have hθ := w270241.w477668
  have hc := w270241.w735085
  have hg : g ≤ G w473844.m := hgm.le.trans (hG.v269580 _).le
  set t := aeval w473844.Z.ξ (w809924 θ qs) with ht
  set W := w577855 w473844.Z ω with hW
  set N := G^[6] w473844.m with hN
  obtain ⟨I₀, hI₀⟩ : ∃ I, w473844.Z.v015178 W I ≠ 0 :=
    w379107 W (w655028 k r ι ρ deg hρ ω w473844.Z w473844.eqns).2.1
  have w346771 : ∀ (b : Fin (r + 1)) I, w473844.Z.v015178 W I ∈ w473844.Z.w360413 W t e b := fun b I =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))
  let quot : B → w473844.Z.K → (Fin w473844.Z.n → Fin ω.g) → w473844.Z.K := fun b f₀ I =>
    (w473844.Z.v015178 W I / f₀) ^ N / w473844.w (w421540.v589447 b)
  have hquot : ∀ (b : B) (f₀ : w473844.Z.w360413 W t e b) (I : Fin w473844.Z.n → Fin ω.g),
      ∃ S : Finset w473844.Z.K, f₀.1 ≠ 0 →
      Field.w133511 (G^[8] w473844.m) w473844.w328027.y S ∧ (∀ a ∈ S, a ∈ gen w473844.w341513) ∧
      ∀ (F' : Type) [Field F'] (p : w439130.V.v294081 w473844.Z.K F'), (∀ a ∈ S, a ∈ p.A) →
        (∀ i, w473844.w548613 ω b f₀.1 i ∈ p.A) → quot b f₀.1 I ∈ p.A →
        ∀ (w : AbsoluteValue F' ℝ) (μ' : ℝ), 1 ≤ μ' → (∀ a ∈ S, w (p.val a) ≤ μ') →
        (∀ i, w (p.val (w473844.w548613 ω b f₀.1 i)) ≤ 1) →
        w (p.val (quot b f₀.1 I)) ≤ G^[8] w473844.m * μ' ∧
          (IsNonarchimedean w → w (p.val (quot b f₀.1 I)) ≤ μ') := by
    intro b f₀ I
    by_cases h0 : f₀.1 = 0
    · exact ⟨∅, fun h => absurd h0 h⟩
    · have w498488 : G^[5] w473844.m ≤ G^[7] w473844.m := hG.w324033 (by norm_num) le_rfl
      obtain ⟨S, hS⟩ := w432456 w473844.w328027 (G^[7] w473844.m) Unit _ w473844.w341513 (w473844.w548613 ω b f₀.1)
        (quot b f₀.1 I) (w272161 w498488 (w473844.w931824 hG hr))
        (w272161 w498488 (w473844.w100401 hG w947525 hr hg w695476 hc hs w240261 hB b f₀.2 h0).1)
        (w473844.w100280 hG w947525 hr hg hc hs w240261 hB b f₀.2 h0 I)
        (w473844.w815554 hG w947525 hr hθ hρ hg w695476 hc hs w240261 hB b f₀.2 h0 I)
      exact ⟨S, fun _ => hS⟩
  choose w283887 w009901 using hquot
  have w275348 : ∀ a : w473844.Z.K, ∃ c : k, a ∈ gen w473844.w341513 → algebraMap k w473844.Z.K c = a :=
    fun a => by
      by_cases ha : a ∈ gen w473844.w341513
      · obtain ⟨c, hc⟩ := w473844.w785329 ha
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h => absurd h ha⟩
  choose pull w275348 using w275348
  let nonzero : ∀ b : B, Finset (w473844.Z.w360413 W t e b) := fun b =>
    Finset.univ.filter fun f₀ => f₀.1 ≠ 0
  let S : Finset k := Finset.univ.biUnion fun b : B => (nonzero b).biUnion fun f₀ =>
    Finset.univ.biUnion fun I => (w283887 b f₀ I).image pull
  let 𝒢 : Finset w473844.Z.K := insert (w473844.Z.v015178 W I₀)⁻¹ (Finset.univ.biUnion fun b : B =>
    w473844.Z.w360413 W t e b ∪ (nonzero b).biUnion fun f₀ =>
      (w473844.Z.w360413 W t e b).image (· / f₀.1) ∪ Finset.univ.image fun I => quot b f₀.1 I)
  have w556545 : (w473844.Z.v015178 W I₀)⁻¹ ∈ 𝒢 := Finset.mem_insert_self _ _
  have w611355 : ∀ (b : B) {f}, f ∈ w473844.Z.w360413 W t e b → f ∈ 𝒢 := fun b f hf =>
    Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_union_left _ hf⟩)
  have w705182 : ∀ (b : B) (f₀ : w473844.Z.w360413 W t e b) {f}, f₀.1 ≠ 0 →
      f ∈ w473844.Z.w360413 W t e b → f / f₀.1 ∈ 𝒢 :=
    fun b f₀ f h0 hf => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)⟩)⟩)
  have w934240 : ∀ (b : B) (f₀ : w473844.Z.w360413 W t e b) (I), f₀.1 ≠ 0 → quot b f₀.1 I ∈ 𝒢 :=
    fun b f₀ I h0 => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ I))⟩)⟩)
  have hI : Fintype.card (Fin w473844.Z.n → Fin ω.g) ≤ G w473844.m := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hG.v049081 (i := 0) w695476 ((Nat.le_succ_of_le w473844.w804391).trans hr)
  have w942288 : ∀ b : B, (nonzero b).card ≤ G^[3] w473844.m := fun b =>
    (Finset.card_filter_le _ _).trans (by
      rw [Finset.card_univ, Fintype.card_coe]
      exact w473844.w613720 hG hr w695476 t b)
  have w536209 : (Finset.univ : Finset B).card ≤ w473844.m := by
    rw [Finset.card_univ, Fintype.card_coe]
    exact (Finset.card_le_univ B).trans (by simpa using hr)
  refine ⟨N, 𝒢, S, G^[8] w473844.m, lt_of_lt_of_le (by omega) (hG.w016201 6 _),
    hG.w324033 (by norm_num) le_rfl, hG.w324033 (by norm_num) le_rfl, ?_, ?_, ?_, ?_⟩
  · have w817763 : ∀ b f₀ I, f₀ ∈ nonzero b → (w283887 b f₀ I).card ≤ G^[8] w473844.m :=
      fun b f₀ I h => (w009901 b f₀ I (Finset.mem_filter.mp h).2).1.1
    have w004267 : G w473844.m * G^[8] w473844.m ≤ G^[9] w473844.m :=
      hG.v904578 (hG.w324033 (i := 1) (by norm_num) le_rfl) le_rfl
    have w754179 : G^[3] w473844.m * (G w473844.m * G^[8] w473844.m) ≤ G^[10] w473844.m :=
      hG.v904578 (hG.w324033 (by norm_num) le_rfl) w004267
    have w206190 : w473844.m * (G^[3] w473844.m * (G w473844.m * G^[8] w473844.m)) ≤ G^[11] w473844.m :=
      hG.v904578 (hG.w016201 10 _) w754179
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => ?_).trans
      ((Nat.mul_le_mul w536209 le_rfl).trans w206190)
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun f₀ hf₀ => ?_).trans
      (Nat.mul_le_mul (w942288 b) le_rfl)
    refine (Finset.card_biUnion_le_card_mul _ _ _ fun I _ =>
      Finset.card_image_le.trans (w817763 b f₀ I hf₀)).trans (Nat.mul_le_mul ?_ le_rfl)
    simpa using hI
  · intro c hc'
    simp only [S, nonzero, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc'
    obtain ⟨b, f₀, hf₀, I, a, ha, rfl⟩ := hc'
    obtain ⟨w794032, hgen, -⟩ := w009901 b f₀ I hf₀
    have hac := w275348 a (hgen a ha)
    have halg : IsAlgebraic ℚ a :=
      hac ▸ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (pull a)).algebraMap
    obtain ⟨p, hp0, hpb, hpa⟩ := w103468 w473844.indep (w794032.2 a ha) halg
    refine ⟨p, hp0, v992012.mono (hG.w324033 (by norm_num) le_rfl) hpb,
      (algebraMap k w473844.Z.K).injective ?_⟩
    rw [map_zero, ← hpa]
    conv_rhs => rw [← hac]
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  · have hsize := fun (b : B) {f} (hf : f ∈ w473844.Z.w360413 W t e b) =>
      w473844.w312301 hG w947525 hr hg hc hs w240261 hB b hf
    have w428469 : 1 ≤ G^[4] w473844.m := le_trans (by omega) (hr.trans (hG.w016201 4 _))
    refine ⟨?_, fun y hy => ?_⟩
    · have h4 : G^[3] w473844.m + G w473844.m ≤ G^[4] w473844.m :=
        hG.v707039 le_rfl (hG.w324033 (i := 1) (by norm_num) le_rfl)
      have h5 : G^[3] w473844.m * G^[4] w473844.m ≤ G^[5] w473844.m :=
        hG.v904578 (hG.w324033 (by norm_num) le_rfl) le_rfl
      have w911673 : G^[3] w473844.m + G^[3] w473844.m * G^[4] w473844.m ≤ G^[6] w473844.m :=
        hG.v707039 (hG.w324033 (by norm_num) le_rfl) h5
      have h7 : w473844.m * G^[6] w473844.m ≤ G^[7] w473844.m := hG.v904578 (hG.w016201 6 _) le_rfl
      have w376869 : G^[7] w473844.m + 1 ≤ G^[11] w473844.m :=
        (Nat.add_le_add_right (hG.w324033 (i := 7) (j := 10) (by norm_num) le_rfl) 1).trans
          ((hG.v269580 _).trans_le (by rw [← Function.iterate_succ_apply' G 10 w473844.m]))
      refine (Finset.card_insert_le _ _).trans (le_trans (Nat.add_le_add_right ?_ 1) w376869)
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => ?_).trans
        ((Nat.mul_le_mul w536209 le_rfl).trans h7)
      refine (Finset.card_union_le _ _).trans
        (le_trans (Nat.add_le_add (w473844.w613720 hG hr w695476 t b) ?_) w911673)
      refine (Finset.card_biUnion_le_card_mul _ _ _ fun f₀ _ => ?_).trans
        (Nat.mul_le_mul (w942288 b) le_rfl)
      refine (Finset.card_union_le _ _).trans (le_trans (Nat.add_le_add
        (Finset.card_image_le.trans (w473844.w613720 hG hr w695476 t b))
        (Finset.card_image_le.trans ?_)) h4)
      simpa using hI
    · simp only [𝒢, nonzero, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter] at hy
      rcases hy with rfl | ⟨b, hy | ⟨f₀, w029106, ⟨f, hf, rfl⟩ | ⟨I, rfl⟩⟩⟩
      · have h := hsize ⟨o, (hB o).mpr w473844.w098373⟩ (w346771 o I₀)
        exact w854558.mono (hG.w324033 (i := 5) (by norm_num) le_rfl)
          (w947525.w496484.v308409 h)
      · exact w854558.mono (hG.w324033 (by norm_num) le_rfl) (hsize b hy)
      · exact w854558.mono (hG.w324033 (i := 5) (by norm_num) le_rfl)
          (w872400 w947525 _ w428469 (hsize b hf) (hsize b f₀.2) w029106)
      · exact w854558.mono (hG.w324033 (by norm_num) le_rfl)
          (w473844.w100280 hG w947525 hr hg hc hs w240261 hB b f₀.2 w029106 I)
  · intro φ w552858 w667744
    have w990670 := v963597.w794513.v122144 _ w552858
      (w611355 ⟨o, (hB o).mpr w473844.w098373⟩ (w346771 o I₀)) w556545 hI₀
    refine ⟨fun h => w990670.1 (congrFun h I₀), fun v b hb => ?_⟩
    have w565051 : 0 < v (z o) := v.pos w473844.w098373
    have hzb : z b ≠ 0 := fun h => by
      have h1 := hb o
      rw [h, map_zero] at h1
      exact absurd h1 (not_le.mpr w565051)
    let w490702 : B := ⟨b, (hB b).mpr hzb⟩
    obtain ⟨f₀, hf₀, hmax⟩ :=
      Finset.exists_max_image (w473844.Z.w360413 W t e b) (fun f => v (φ.val f)) ⟨_, w346771 b I₀⟩
    obtain ⟨I₁, -, w651298⟩ := Finset.exists_max_image Finset.univ
      (fun I => v (φ.val (w473844.Z.v015178 W I))) ⟨I₀, Finset.mem_univ _⟩
    have w696855 : 0 < v (φ.val (w473844.Z.v015178 W I₀)) := v.pos w990670.1
    have hY : 0 < v (φ.val f₀) := w696855.trans_le (hmax _ (w346771 b I₀))
    have hX : 0 < v (φ.val (w473844.Z.v015178 W I₁)) := w696855.trans_le (w651298 _ (Finset.mem_univ _))
    have w029106 : f₀ ≠ 0 := fun h => by
      rw [h, w439130.V.v294081.v767216, map_zero] at hY
      exact lt_irrefl _ hY
    obtain ⟨-, hgen, hbound⟩ := w009901 w490702 ⟨f₀, hf₀⟩ I₁ w029106
    have hSA : ∀ a ∈ w283887 w490702 ⟨f₀, hf₀⟩ I₁, a ∈ φ.A ∧ φ.val a = algebraMap k F (pull a) :=
      fun a ha => by
        have h := w552858.2.2.2 (pull a)
        rw [w275348 a (hgen a ha)] at h
        exact h
    have w903681 : ∀ a ∈ w283887 w490702 ⟨f₀, hf₀⟩ I₁, pull a ∈ S := fun a ha =>
      Finset.mem_biUnion.mpr ⟨w490702, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨⟨f₀, hf₀⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, w029106⟩,
        Finset.mem_biUnion.mpr ⟨I₁, Finset.mem_univ _, Finset.mem_image_of_mem _ ha⟩⟩⟩
    have hζ : ∀ l, v (z l / z o) ≤ v (z b / z o) := fun l => by
      rw [map_div₀, map_div₀]
      exact div_le_div_of_nonneg_right (hb l) w565051.le
    have w396909 : 0 < v (z b / z o) := v.pos (div_ne_zero hzb w473844.w098373)
    have w700477 := hbound F φ (fun a ha => (hSA a ha).1) (fun i => ?_)
      (w552858.2.1 _ (w934240 w490702 ⟨f₀, hf₀⟩ I₁ w029106)) v (max 1 (⨆ c : S, v (algebraMap k F c)))
      (le_max_left _ _) (fun a ha => ?_) (fun i => ?_)
    rotate_left
    · rcases i with l | ⟨f, hf⟩
      · exact (w667744 _).1
      · exact w552858.2.1 _ (w705182 w490702 ⟨f₀, hf₀⟩ w029106 hf)
    · rw [(hSA a ha).2]
      exact le_max_of_le_right (le_ciSup (f := fun c : S => v (algebraMap k F c))
        (Finite.bddAbove_range _) (⟨pull a, w903681 a ha⟩ : S))
    · rcases i with l | ⟨f, hf⟩
      · change v (φ.val (w473844.w (w421540.v687809 l w490702))) ≤ 1
        rw [(w667744 _).2]
        change v ((z l / z o) / (z b / z o)) ≤ 1
        rw [map_div₀]
        exact div_le_one_of_le₀ (hζ l) w396909.le
      · change v (φ.val (f / f₀)) ≤ 1
        have h1 : φ.val (f / f₀ * f₀) = φ.val (f / f₀) * φ.val f₀ :=
          φ.v939105 (w552858.2.1 _ (w705182 w490702 ⟨f₀, hf₀⟩ w029106 hf)) (w552858.2.1 _ (w611355 w490702 hf₀))
        rw [div_mul_cancel₀ _ w029106] at h1
        have h2 : v (φ.val f) ≤ v (φ.val f₀) := hmax f hf
        rw [h1, map_mul] at h2
        exact (mul_le_iff_le_one_left hY).mp h2
    have w177663 : ⨆ l, v (z l / z o) = v (z b / z o) :=
      le_antisymm (ciSup_le hζ)
        (le_ciSup (f := fun l => v (z l / z o)) (Finite.bddAbove_range _) b)
    have : Nonempty (Fin w473844.Z.n → Fin ω.g) := ⟨I₀⟩
    have w958578 : ⨆ I, v (φ.val (w473844.Z.v015178 W I)) = v (φ.val (w473844.Z.v015178 W I₁)) :=
      le_antisymm (ciSup_le fun I => w651298 I (Finset.mem_univ _))
        (le_ciSup (f := fun I => v (φ.val (w473844.Z.v015178 W I))) (Finite.bddAbove_range _) I₁)
    have w169087 : w245940 w473844.Z ω t e φ v b = v (φ.val f₀) := by
      have : Nonempty (w473844.Z.w360413 W t e b) := ⟨⟨f₀, hf₀⟩⟩
      exact le_antisymm (ciSup_le fun f => hmax f f.2)
        (le_ciSup (f := fun f : w473844.Z.w360413 W t e b => v (φ.val f)) (Finite.bddAbove_range _)
          ⟨f₀, hf₀⟩)
    have hs0 := w473844.w607643 hs w240261 hB w490702
    have hσ : 0 < v (aeval (fun l => z l / z o) (w809924 θ qs)) :=
      v.pos (w473844.w273537 hs w240261)
    have hxK : quot w490702 f₀ I₁ * w473844.w (w421540.v589447 w490702) * f₀ ^ N = w473844.Z.v015178 W I₁ ^ N := by
      simp only [quot]
      field_simp
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ w029106)]
    have w978027 := w552858.2.1 _ (w934240 w490702 ⟨f₀, hf₀⟩ I₁ w029106)
    have w240577 := w552858.2.1 _ (w611355 w490702 hf₀)
    have w438260 := w552858.2.1 _ (w611355 w490702 (w346771 b I₁))
    have w401429 := w667744 (w421540.v589447 w490702)
    have w576019 : φ.val (quot w490702 f₀ I₁) * φ.val (w473844.w (w421540.v589447 w490702)) * φ.val f₀ ^ N =
        φ.val (w473844.Z.v015178 W I₁) ^ N := by
      rw [← φ.v855644 w240577, ← φ.v939105 w978027 w401429.1,
        ← φ.v939105 (φ.A.mul_mem w978027 w401429.1) (pow_mem w240577 N), hxK, φ.v855644 w438260]
    have w023143 : w034303 (B := B) θ qs e z o (w421540.v589447 w490702) =
        aeval (fun l => z l / z o) (w809924 θ qs) / (z b / z o) ^ e := rfl
    rw [w401429.2, w023143] at w576019
    have hrel := congrArg v w576019
    simp only [map_mul] at hrel
    rw [map_div₀ v (aeval (fun l => z l / z o) (w809924 θ qs)) ((z b / z o) ^ e)] at hrel
    simp only [map_pow] at hrel
    have hQ : v (φ.val (quot w490702 f₀ I₁)) ≤ (if IsNonarchimedean v then 1 else (G^[8] w473844.m : ℝ)) *
        max 1 (⨆ c : S, v (algebraMap k F c)) := by
      split_ifs with hna
      · rw [one_mul]
        exact w700477.2 hna
      · exact w700477.1
    rw [w177663, w958578, w169087]
    exact w545263 hX hY hσ w396909 hrel hQ

end w618655

end w387988.w607049
