import P.M30886
import P.M06796
import P.M92991

noncomputable section
namespace w439130.w078010
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.V.v817492
  w439130.w966260.v542217 v896959
open w439130.w906888 w439130.w906888.w487073
open w439130.V.v801307 (specialize w807485 v810589 v834387)
open w439130.V.w618655 (v992012 w332159)
open w351061 (ht)
open Fintype (card)

private theorem w324144 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w083392 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : w370835 x ≤
    w168457 x := by
  have h := ((w439130.V.v801307.w692435 F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold w370835
  rw [div_le_iff₀ hd]
  linarith

private theorem w036194 {γ ι φ μ S : Type} [CommRing S] (c : Option γ → S)
    (x : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → S) (j : μ)
    (P : MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ) :
    w021680 c x (rename (v710062 j) P) = w021680 c
        (Sum.elim (fun o => x (.inl o)) fun v => x (.inr (j, v))) P := by
  simp only [w021680, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext v
  rcases v with o | o | v <;> rfl

theorem w614204 (w630835 : w155274) (denominator : w053831)
    (w727006 : w618655.w450958)
    {w452882 w639849 w141995 : ℕ → ℕ} (input : w487071 w452882) (formula : w580424 w639849)
    (merge : w451509.w583528 w141995)
    {γ ι ζ φ μ κ : Type} [Fintype γ] [Fintype ι] [Fintype ζ] [Fintype φ] [Fintype μ] [DecidableEq μ]
        [Fintype κ]
    [Nonempty μ] (𝒜 : w712604 γ ι ζ φ μ κ) (n k len w015617 g₀ w778375 w904413 B B' H : ℕ) (P : ℝ) (w002935 : ℕ → μ)
    (den cof : μ → MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ)
    (num : μ → v834387 ζ φ → MvPolynomial (Option γ ⊕ v810589 ι φ) ℤ)
    (ρ' : κ → MvPolynomial (Option γ ⊕ Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ℤ) (hn : 0 < n)
    (hchain : ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, 𝒜.w267112 p n k len w002935 c)
    (hpres : ∀ j, w807485 (𝒜.v738330 j) (n * k) 0 (den j) (cof j) (num j))
    (w694965 : ∀ (R : Type) [CommRing R] (c' : Option γ → R)
        (x : Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2) → R) (c : γ → R)
      (t : ι → R), (∀ a, c' (some a) = c' none * c a) →
          (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
      ∀ i, w021680 c' x (ρ' i) = (c' none * x (.inl none)) ^ w015617 * w021680 c t (𝒜.ρ i))
    (w249795 : n + k + card φ + card μ ≤ w015617) (w460933 : 𝒜.v074912 w015617)
    (w193438 : ∀ j, v992012 w015617 (den j) ∧ v992012 w015617 (cof j) ∧ ∀ l, v992012 w015617 (num j l))
    (w498175 : w452882 w015617 ≤ w778375)
    (hyL : n + len + card (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) + card
        (μ × v834387 ζ φ) + card κ ≤ w904413)
    (hyg : w904413 ≤ w778375) (hden : v992012 w778375 (∏ j, rename (v710062 j) (den j)))
    (hnum : ∀ l : μ × v834387 ζ φ, v992012 w778375
      (rename (v710062 l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1, rename (v710062 j) (den j)))
    (w833284 : ∀ i, v992012 w778375 (ρ' i)) (hB : w639849 w904413 = B) (hB1 : 1 ≤ B)
    (hg₀ : card ζ + card φ + n * k ≤ g₀) (hH : H ≤ g₀) (hN : 4 * w141995 g₀ + 4 ≤ w778375)
    (w394241 : k < w778375) (w075378 : card γ + 2 ≤ w778375) (w262778 : card ι * k + 2 ≤ w778375) (hBB' : B ≤ B')
    (hP : 3 * ((w778375 : ℝ) + 2) ^ B ≤ P)
    (w244452 : ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F), 1 ≤ J →
      (∀ a, ht (c a) ≤ J) → (∀ l, ht (t l) ≤ k * J) → w021680 c t 𝒜.D ≠ 0 →
      (∀ j f i, ht (w021680 c t (𝒜.z j f i) / w021680 c t 𝒜.D) ≤ H * J) ∧
        ∀ j f, ht (w021680 c t (𝒜.β j f) / w021680 c t 𝒜.D) ≤ H * J) :
    ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F)
        (a : μ → InfinitePlace F → φ)
      (b : μ → FinitePlace F → φ), P * (v274497.v319926 c + w067547 B' F) ≤ J →
          (∀ l, ht (t l) ≤ k * J) →
      w021680 c t 𝒜.D ≠ 0 → (∀ j f, w021680 c t (𝒜.β j f) ≠ 0) → (∀ i, w021680 c t (𝒜.ρ i) = 0) →
      (∀ j (w : InfinitePlace F) i, w (w021680 c t (𝒜.z j (a j w) i) / w021680 c t 𝒜.D) ≤ 1) →
      (∀ j (w : FinitePlace F) i, w (w021680 c t (𝒜.z j (b j w) i) / w021680 c t 𝒜.D) ≤ 1) →
      ¬ ∀ i < len, finrank ℚ F * J ≤
        w136331 (fun f => w021680 c t (𝒜.β (w002935 i) f) / w021680 c t 𝒜.D) (a (w002935 i))
            (b (w002935 i)) := by
  classical
  subst hB
  obtain ⟨N, w729139, w309768⟩ := merge ζ φ (n * k) g₀ (H : ℝ) hg₀ (by exact_mod_cast hH)
  intro F _ _ J c t a b w513829 w654578 hD hβ hρ hinf hfin horder
  have house := w439130.V.v801307.w692435
  have w721259 : ∀ x : 𝓞 F, 0 ≤ w168457 x := fun x => ((house F).2 x 0).2.2.2.1
  have inj := IsFractionRing.injective (𝓞 F) F
  have w713276 : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have w579870 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hs1 : 1 ≤ w067547 B' F := ((w630835 F).2 B').1
  have hfE : w697787 F ≤ w067547 B' F := by
    rw [← (w630835 F).1]; exact ((w630835 F).2 1).2.2 _ (hB1.trans hBB')
  have w527309 : 1 ≤ w697787 F := by rw [← (w630835 F).1]; exact ((w630835 F).2 1).1
  have hsB : w067547 (w639849 w904413) F ≤ w067547 B' F := ((w630835 F).2 _).2.2 _ hBB'
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ((w778375 : ℝ) + 2) ^ w639849 w904413 := ⟨_, rfl⟩
  have w570257 : (0 : ℝ) ≤ w778375 := Nat.cast_nonneg w778375
  have w180066 : (w778375 : ℝ) + 2 ≤ Q := by
    rw [hQ]; exact le_self_pow₀ (by linarith) (by omega)
  have w307765 : 0 < Q := by linarith
  have hN' : 4 * (N : ℝ) + 4 ≤ w778375 := by
    have : 4 * N + 4 ≤ w778375 := by omega
    exact_mod_cast this
  have w022392 : 0 ≤ ∑ x, ht (c x) := Finset.sum_nonneg fun x _ => w324144 _
  have w270960 : v274497.v319926 c = 1 + ∑ x, ht (c x) := rfl
  have hPQ : 3 * Q * (v274497.v319926 c + w067547 B' F) ≤ J :=
    le_trans (mul_le_mul_of_nonneg_right (hQ ▸ hP) (by linarith)) w513829
  have hQs : 2 * w067547 B' F ≤ Q * w067547 B' F :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have w261472 : 2 * v274497.v319926 c ≤ Q * v274497.v319926 c :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hJ1 : 1 ≤ J := by linarith
  have w632629 : 0 < J := by linarith
  have w814867 : w697787 F ≤ J := by linarith
  have w723079 : Q * (∑ x, ht (c x) + 2 * w697787 F) ≤ J := by
    have h1 : Q * ∑ x, ht (c x) ≤ Q * v274497.v319926 c :=
      mul_le_mul_of_nonneg_left (by linarith) w307765.le
    have h2 : Q * w697787 F ≤ Q * w067547 B' F := mul_le_mul_of_nonneg_left hfE w307765.le
    linarith
  have w338765 : Q * w067547 (w639849 w904413) F ≤ J := by
    have h1 : Q * w067547 (w639849 w904413) F ≤ Q * w067547 B' F := mul_le_mul_of_nonneg_left hsB w307765.le
    linarith
  have w157548 : ∀ x : ℝ, Q * x ≤ J → x ≤ 1 / Q * J := fun x h => by
    rw [one_div_mul_eq_div, le_div_iff₀' w307765]; exact h
  have w549761 : ∑ x, ht (c x) + 2 * w697787 F ≤ 1 / Q * J := w157548 _ w723079
  have w277847 : ∀ x, ht (c x) ≤ J := fun x => by
    have h1 : ht (c x) ≤ ∑ x, ht (c x) :=
      Finset.single_le_sum (fun y _ => w324144 (c y)) (Finset.mem_univ x)
    linarith
  have hcg : ∑ x, ht (c x) + 2 * w697787 F ≤ w778375 * J := by
    have h1 : 1 / Q * J ≤ J := by
      rw [one_div_mul_eq_div, div_le_iff₀ w307765]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Q by linarith) w632629.le
      linarith
    have h2 : 1 * J ≤ w778375 * J := mul_le_mul_of_nonneg_right (by linarith) w632629.le
    linarith
  have h12 : 12 * (N * w697787 F) ≤ J := by
    have h1 : 4 * (N : ℝ) * w697787 F ≤ Q * w697787 F :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : Q * w697787 F ≤ Q * w067547 B' F := mul_le_mul_of_nonneg_left hfE w307765.le
    linarith
  have w333736 : (N : ℝ) * J ≤ w778375 * J := mul_le_mul_of_nonneg_right (by linarith) w632629.le
  have w564648 : 1 / (w778375 : ℝ) * J ≤ J / 4 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by linarith) w632629.le
  obtain ⟨w871141, w281531, w894119, w813885, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, w595534, w071845, w906578, w500833⟩ := denominator F ι Finset.univ t
  have w371273 : ∑ l ∈ Finset.univ, ht (t l) + 2 * w697787 F ≤ w778375 * J := by
    have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card ι * (k * J) :=
      calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : ι, (k : ℝ) * J := Finset.sum_le_sum fun l _ => w654578 l
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have w456064 : (card ι : ℝ) * k + 2 ≤ w778375 := by exact_mod_cast w262778
    have h1 := mul_le_mul_of_nonneg_right w456064 w632629.le
    linarith
  obtain ⟨hz, w909999⟩ := w244452 F J c t hJ1 w277847 w654578 hD
  have hm := fun j : μ => w309768 F J (fun f i => w021680 c t (𝒜.z j f i) / w021680 c t 𝒜.D)
    (fun f => w021680 c t (𝒜.β j f) / w021680 c t 𝒜.D) (a j) (b j) w814867 (hz j)
    (fun f => ⟨div_ne_zero (hβ j f) hD, w909999 j f⟩) (hfin j) (hinf j)
  choose nn ww w580876 gg w018871 w902096 w037812 w806694 w074214 w242643 using hm
  have w221587 : ∀ j, 0 ≤ w806694 j ∧ 0 ≤ w074214 j := fun j => by
    obtain ⟨w653346, hyg, -, -, -, -, -, -, -, hS0, -, -⟩ := w242643 j
    obtain ⟨w085608, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
    exact ⟨(w721259 _).trans (w653346 w085608 true).2.1, (w721259 _).trans (hyg w085608).1⟩
  let cs : Option γ → 𝓞 F := fun o => o.elim w871141 w281531
  let w476996 : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × v834387 ζ φ → 𝓞 F := Sum.elim
    (Sum.elim (fun o => o.elim mt w595534)
      (fun q => Sum.elim
        (fun r => if r.2 = 2 then w580876 q.1 r.1 else if r.2 =
            3 then gg q.1 r.1 else nn q.1 r.1 (decide (r.2 = 1)))
        (fun r => if r = 0 then w018871 q.1 else w902096 q.1) q.2))
    (fun l => l.2.elim (w037812 l.1) fun r => ww l.1 r.1 r.2.1 r.2.2)
  let τ : (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) ⊕ μ × v834387 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (w778375 : ℝ))
      (fun q => Sum.elim
        (fun r => if r.2 = 2 then w074214 q.1 / J else if r.2 = 3 then (w778375 : ℝ) else w806694 q.1 / J)
        (fun r => if r = 0 then (w778375 : ℝ) else w168457 (w902096 q.1) / J) q.2))
    (fun l => l.2.elim (w778375 : ℝ) fun _ => w806694 l.1 / J)
  let xj : μ → v810589 ι φ → 𝓞 F := fun j =>
    Sum.elim (fun o => w476996 (.inl (.inl o))) fun v => w476996 (.inl (.inr (j, v)))
  have w036682 : ∀ j P, w021680 cs (w476996 ∘ Sum.inl) (rename (v710062 j) P) = w021680 cs (xj j) P :=
    fun j P => w036194 cs _ j P
  have w887369 : ∀ j, w021680 cs (xj j) (den j) ≠ 0 ∧
      ∀ o, w021680 cs (xj j) (den j) * w476996 (.inr (j, o)) = w021680 cs (xj j) (num j o) := by
    intro j
    obtain ⟨w653346, hyg, w359384, w984884, w416294, w340323, w646646, w527116, w491374, hS0, w759487, hnorm⟩ := w242643 j
    have hxd : ∀ f s, xj j (v810589.v796865 f s) = nn j f s := by intro f s; cases s <;> rfl
    have hx2 : ∀ f, xj j (.inr (.inl (f, 2))) = w580876 j f := fun f => rfl
    have hx3 : ∀ f, xj j (.inr (.inl (f, 3))) = gg j f := fun f => rfl
    have hP := (hpres j F (fun o => algebraMap (𝓞 F) F (cs o))
        (fun v => algebraMap (𝓞 F) F (xj j v))).2 c t 0
      (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (w500833 l (Finset.mem_univ _)).1)
      (by simp [w930919, w712604.v738330])
    simp only [w712604.v738330, w930919, Polynomial.eval₂_C] at hP
    obtain ⟨w248341, -, w286332⟩ := hP
    have w328628 := fun r s => w439130.V.v801307.w817985.w980571 (n * k)
      (fun v => algebraMap (𝓞 F) F (xj j v)) (w021680 c t 𝒜.D) (fun f => w021680 c t (𝒜.β j f)) hD
          (hβ j) r s
    have hS : ∑ f, algebraMap (𝓞 F) F (xj j (.inr (.inl (f, 2)))) *
        algebraMap (𝓞 F) F (xj j (v810589.v796865 f true)) ^ (n * k) /
          (w021680 c t (𝒜.β j f) / w021680 c t 𝒜.D) =
        ∑ f, (w580876 j f : F) * nn j f true ^ (n * k) / (w021680 c t (𝒜.β j f) / w021680 c t 𝒜.D) := by
      simp only [hx2, hxd]
      try rfl
    have w578794 : ∑ f, algebraMap (𝓞 F) F (xj j (.inr (.inl (f, 3)))) *
        algebraMap (𝓞 F) F (xj j (v810589.v796865 f false)) ^ (n * k) /
          (w021680 c t (𝒜.β j f) / w021680 c t 𝒜.D) =
        ∑ f, (gg j f : F) * nn j f false ^ (n * k) / (w021680 c t (𝒜.β j f) / w021680 c t 𝒜.D) := by
      simp only [hx3, hxd]
      try rfl
    have w728137 : ∏ f, w021680 c t (𝒜.β j f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ j f
    have hunit : IsUnit (w021680 (fun o => algebraMap (𝓞 F) F (cs o))
        (fun v => algebraMap (𝓞 F) F (xj j v)) (den j)) := by
      refine w248341.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f =>
          isUnit_iff_ne_zero.mpr (hβ j f),
        ?_, ?_, ?_⟩
      · exact isUnit_iff_ne_zero.mpr (w713276 w894119)
      · exact isUnit_iff_ne_zero.mpr (w713276 w071845)
      · intro f s
        rw [hxd]
        exact isUnit_iff_ne_zero.mpr (w713276 (w653346 f s).1)
      · intro r
        fin_cases r
        · exact isUnit_iff_ne_zero.mpr (w713276 w416294)
        · exact isUnit_iff_ne_zero.mpr (w713276 w646646)
      · rw [w328628, hS]
        exact isUnit_iff_ne_zero.mpr (mul_ne_zero w728137 hS0)
    have hden : algebraMap (𝓞 F) F (w021680 cs (xj j) (den j)) =
        w021680 (fun o => algebraMap (𝓞 F) F (cs o)) (fun v => algebraMap (𝓞 F) F (xj j v))
            (den j) :=
      w439130.V.v801307.w817985.w890621 _ _ _
    have hrel := (w286332 hunit (fun l => algebraMap (𝓞 F) F (w476996 (.inr (j, l))))).mpr
        ⟨fun f s i => by
        change w021680 c t 𝒜.D * algebraMap (𝓞 F) F (ww j f s i) = _
        have hw : algebraMap (𝓞 F) F (ww j f s i) = algebraMap (𝓞 F) F (nn j f s) *
            (w021680 c t (𝒜.z j f i) / w021680 c t 𝒜.D) := ((w653346 f s).2.2 i).1
        rw [hxd, hw]
        field_simp, by
        rw [w328628, w328628, hS, w578794]
        change algebraMap (𝓞 F) F (w902096 j) * _ =
          algebraMap (𝓞 F) F (w018871 j) * (_ + algebraMap (𝓞 F) F (w037812 j) * _)
        linear_combination (∏ f, w021680 c t (𝒜.β j f)) * w759487⟩
    refine ⟨fun h0 => hunit.ne_zero (by rw [← hden, h0, map_zero]), fun o => inj ?_⟩
    rw [map_mul, hden, w439130.V.v801307.w817985.w890621]
    exact hrel o
  have w167635 : w505932 (∏ j, rename (v710062 j) (den j))
      (fun l : μ × v834387 ζ φ => rename (v710062 l.1) (num l.1 l.2) * ∏ j ∈ Finset.univ.erase l.1,
        rename (v710062 j) (den j)) w778375 (w639849 w904413) (1 / ((w778375 : ℝ) + 2) ^ w639849 w904413) J cs w476996 τ w871141 := by
    rw [← hQ]
    refine ⟨w157548 _ w338765, ?_, ?_, ?_, ?_, ⟨w894119, (w083392 w871141).trans (w813885.trans hcg)⟩⟩
    · intro o
      cases o with
      | none => exact w813885.trans w549761
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans w549761
    · rintro ((o | ⟨j, ⟨f, r⟩ | r⟩) | ⟨j, o⟩)
      · cases o with
        | none => exact ⟨w906578.trans w371273, le_rfl⟩
        | some l => exact ⟨(w500833 l (Finset.mem_univ _)).2.trans w371273, le_rfl⟩
      · obtain ⟨w653346, hyg, w359384, w984884, -⟩ := w242643 j
        fin_cases r
        · refine ⟨?_, ?_⟩
          · change w168457 (nn j f false) ≤ w806694 j / J * J
            rw [div_mul_cancel₀ _ w632629.ne']; exact (w653346 f false).2.1
          · change w806694 j / J ≤ w778375
            rw [div_le_iff₀ w632629]; exact w359384.trans w333736
        · refine ⟨?_, ?_⟩
          · change w168457 (nn j f true) ≤ w806694 j / J * J
            rw [div_mul_cancel₀ _ w632629.ne']; exact (w653346 f true).2.1
          · change w806694 j / J ≤ w778375
            rw [div_le_iff₀ w632629]; exact w359384.trans w333736
        · refine ⟨?_, ?_⟩
          · change w168457 (w580876 j f) ≤ w074214 j / J * J
            rw [div_mul_cancel₀ _ w632629.ne']; exact (hyg f).1
          · change w074214 j / J ≤ w778375
            rw [div_le_iff₀ w632629]; exact w984884.trans w333736
        · refine ⟨?_, le_rfl⟩
          change w168457 (gg j f) ≤ w778375 * J
          exact (hyg f).2.trans w333736
      · obtain ⟨-, -, -, -, -, w340323, -, w527116, -⟩ := w242643 j
        fin_cases r
        · refine ⟨?_, le_rfl⟩
          change w168457 (w018871 j) ≤ w778375 * J
          exact w340323.trans w333736
        · refine ⟨?_, ?_⟩
          · change w168457 (w902096 j) ≤ w168457 (w902096 j) / J * J
            rw [div_mul_cancel₀ _ w632629.ne']
          · change w168457 (w902096 j) / J ≤ w778375
            rw [div_le_iff₀ w632629]
            exact (w527116.trans (mul_le_mul_of_nonneg_left w814867 (Nat.cast_nonneg N))).trans w333736
      · obtain ⟨w653346, -, w359384, -, -, -, -, -, w491374, -⟩ := w242643 j
        cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change w168457 (w037812 j) ≤ w778375 * J
          exact w491374.trans w333736
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change w168457 (ww j f s i) ≤ w806694 j / J * J
            rw [div_mul_cancel₀ _ w632629.ne']; exact ((w653346 f s).2.2 i).2
          · change w806694 j / J ≤ w778375
            rw [div_le_iff₀ w632629]; exact w359384.trans w333736
    · rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => by rw [w036682]; exact (w887369 j).1
    · rintro ⟨j, o⟩
      change w021680 cs (w476996 ∘ Sum.inl) (∏ j, rename (v710062 j) (den j)) * w476996 (.inr (j, o)) =
        w021680 cs (w476996 ∘ Sum.inl) (rename (v710062 j) (num j o) * ∏ j' ∈ Finset.univ.erase j,
          rename (v710062 j') (den j'))
      rw [map_prod, map_mul, map_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [w036682]
      rw [mul_right_comm, (w887369 j).2 o]
  have w192203 : ∀ i, w021680 cs (w476996 ∘ Sum.inl) (ρ' i) = 0 := by
    intro i
    apply inj
    have h := w694965 F (fun g => algebraMap (𝓞 F) F (cs g))
        (fun l => algebraMap (𝓞 F) F ((w476996 ∘ Sum.inl) l)) c t
      (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (w500833 l (Finset.mem_univ _)).1) i
    rw [w439130.V.v801307.w817985.w890621, h, hρ i, mul_zero, map_zero]
  have hγ : ∀ i < len, 0 ≤ w168457 (w902096 (w002935 i)) / J + w074214 (w002935 i) / J + ((n * k : ℕ) : ℝ) *
      (w806694 (w002935 i) / J) ∧
      (w168457 (w902096 (w002935 i)) / J + w074214 (w002935 i) / J + ((n * k : ℕ) : ℝ) * (w806694 (w002935 i) / J) + 1 / w778375) * J ≤
        w370835 (w476996 (.inl (.inr (w002935 i, .inr 0)))) := by
    intro i hi
    obtain ⟨-, -, -, -, -, -, -, w527116, -, -, -, hnorm⟩ := w242643 (w002935 i)
    refine ⟨add_nonneg (add_nonneg (div_nonneg (w721259 _) w632629.le) (div_nonneg (w221587 _).2 w632629.le))
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (w221587 _).1 w632629.le)), ?_⟩
    change _ ≤ w370835 (w018871 (w002935 i))
    have w088828 : J ≤ w136331 (fun f => w021680 c t (𝒜.β (w002935 i) f) / w021680 c t 𝒜.D) (a (w002935 i))
        (b (w002935 i)) /
        finrank ℚ F := by
      rw [le_div_iff₀ w579870]; linarith only [horder i hi]
    have expand : (w168457 (w902096 (w002935 i)) / J + w074214 (w002935 i) / J + ((n * k : ℕ) : ℝ) *
        (w806694 (w002935 i) / J) + 1 / w778375) * J =
        w168457 (w902096 (w002935 i)) + w074214 (w002935 i) + ((n * k : ℕ) : ℝ) * w806694 (w002935 i) + 1 / w778375 * J := by
      rw [add_mul, add_mul, add_mul, div_mul_cancel₀ _ w632629.ne', div_mul_cancel₀ _ w632629.ne',
          mul_assoc,
        div_mul_cancel₀ _ w632629.ne']
    refine expand.trans_le ?_
    have h1 : w074214 (w002935 i) + ((n * k : ℕ) : ℝ) * w806694 (w002935 i) + J - N * w697787 F ≤
        w370835 (w018871 (w002935 i)) := by
      linarith only [hnorm, w088828]
    linarith only [h1, w527116, h12, w564648, w632629]
  refine formula (Option γ) (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) (μ × v834387 ζ φ) κ _ _ ρ'
    (fun a => .inr (w002935 a, .inr 0)) n len w904413 w778375 hn hyL hyg hden hnum w833284 F J
    (fun a => w168457 (w902096 (w002935 a)) / J + w074214 (w002935 a) / J + ((n * k : ℕ) : ℝ) * (w806694 (w002935 a) / J)) cs w476996
        τ w871141 w167635
    w192203 hγ ?_
  intro p _ s hp hsN
  have hu : s w871141 * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
  have w673740 : ∀ g, (s ∘ cs) (some g) = (s ∘ cs) none * (↑hsN.unit⁻¹ * s (w281531 g)) := fun g => by
    change s (w281531 g) = s w871141 * (↑hsN.unit⁻¹ * s (w281531 g))
    rw [← mul_assoc, hu, one_mul]
  exact input γ ι ζ φ μ κ 𝒜 n k len w015617 w002935 den cof num ρ' hn hpres w249795 w460933 w193438 w694965 p
      (s ∘ cs) _ w673740
    (hchain p (w394241.trans hp) _) τ (fun j => w806694 j / J) (fun j => w074214 j / J)
    (fun j => ⟨div_nonneg (w221587 j).1 w632629.le, fun f =>
        ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩⟩)
    w778375 w498175

end w439130.w078010
