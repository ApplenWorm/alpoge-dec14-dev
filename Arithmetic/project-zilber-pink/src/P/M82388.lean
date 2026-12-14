module
public import P.M30483
public import P.M43750
public import P.M98436
public import P.M05796
public import P.M16212
public import P.M39256
public import P.M57568
public import P.M47365
public import P.M27479
public import P.M19182

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

private theorem w699878 {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.v090508 (0 : w.W.M.F) R B e := by
  have hr : w032032 (0 : w.W.M.F) 0 := ⟨(w925144 one_pos).2.1, (w925144 one_pos).2.2⟩
  refine ⟨(0 : w.W.M.F).w219048, (Ext.IsRat.w219048 (w553956.w545799 _) hr).mono ?_ ?_, ?_⟩
  · simp [w560912.w745794]; linarith
  · rw [w553956.w973360]; linarith
  · have w749115 : w357961.v296260 (w.W.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact w.W.mass
    rw [v645675.w979750 w749115, w560912.w745794, abs_zero];   exact he

private theorem w343057 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type} (u : σ → X) :
    w381257 (∅ : Finset σ) u = 0 := by
  unfold w381257
  simp

private theorem w870005 {σ : Type} [Fintype σ] [DecidableEq σ] (P : Nat.Primes) (n : ℕ)
    (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ α, w849085 n (a α)) (E : σ → w131897 → ZMod ((P : ℕ) ^ n))
    (hE : w369767 fun ω α => E α ω) (ha0 : ∀ α, a α = 0) :
    (w381257 Finset.univ fun α => w.v886128.v439092 P n (a α) (E α)) = 0 := by
  rw [← w.w951617 P n a ha E hE (∅ : Finset σ) id (fun i hi => absurd hi (Finset.notMem_empty i))
    fun α _ => ha0 α]
  exact w343057 _

private theorem w800769 {ν : Type} [Fintype ν] [DecidableEq ν] {sc : w816080}
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hs : ∀ i, w849085 sc.n (a i)) (ha : ∀ i, a i = 0)
    (V : ν → w131897 → 𝓞 L) : w.w937997 sc a V 0 := by
  classical
  have hT := sc.w487912
  have w743664 := sc.w935568
  refine ⟨w560912.w745794, w699878 w (by linarith) (by linarith) sc.w126749.le, ?_⟩
  refine v052466.w953472.mono (ω := sc.ω) (v052466.w064037 (ω := sc.ω) fun P _ => ?_) (by norm_num)
    fun P _ h => h
  intro E hE
  have hb := w870005 w P sc.n a hs E (by convert hE.1) ha
  rw [w.w156057]
  calc dist (0 : (w.A.res P).M.F) _ = dist (0 : (w.A.res P).M.F) 0 := by congr 1
    _ = 0 := dist_self _
    _ ≤ sc.e := sc.w126749.le

private theorem w949098 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type} (l : List σ)
    (u : σ → X) (q : σ → Bool) (hu : ∀ i ∈ l, q i = false → u i = 0) :
    (l.map u).foldr (· ⊞₂ ·) 0 = ((l.filter q).map u).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have ih' := ih fun j hj => hu j (List.mem_cons_of_mem _ hj)
    cases hq : q i
    · simp [List.filter_cons, hq, hu i List.mem_cons_self hq, ih']
    · simp [List.filter_cons, hq, ih']

private theorem w759057 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type} (l : List σ)
    (u v : σ → X) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w357961.w903466.w933315 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem w462485 {σ : Type} (l : List σ) (q : σ → Bool) (g : σ → ℝ) :
    ((l.filter q).map g).sum = (l.map fun i => if q i then g i else 0).sum := by
  induction l with
  | nil => simp
  | cons i l ih => cases hq : q i <;> simp [List.filter_cons, hq, ih]

private theorem w771606 {σ : Type} [DecidableEq σ] (s : Finset σ) (q : σ → Bool) :
    (s.toList.filter q).length = (s.filter fun i => q i).card := by
  have hnd := (Finset.nodup_toList s).filter q
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp

private theorem w904837 {σ : Type} (l : List σ) (g : σ → ℝ) (c d : ℝ) :
    (l.map fun i => g i * c + d).sum = (l.map g).sum * c + l.length * d := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring


open Classical in
def w897876 {sc' : w816080} {ν : Type} {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (w381627 : Finset (ν × (L ≃ₐ[ℚ] L)))
    (J : ∀ i : w381627, w.w514595 sc' i.1.2 (w340002 i.1.1) (a i.1)) (γ : ν) (X : w131897 → w778835 w.D (w340002 γ)) : w.W.M.F :=
  w381257 Finset.univ fun τ' => if h : (γ, τ') ∈ w381627 then (J ⟨(γ, τ'), h⟩).Y X else 0

set_option maxHeartbeats 800000 in
theorem w317285 {sc sc' : w816080} (hω : w.w231743 sc.ω) {ν : Type} [Fintype ν] [DecidableEq ν]
    {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (w381627 : Finset (ν × (L ≃ₐ[ℚ] L)))
    (ha0 : ∀ i ∉ w381627, a i = 0) (hs : ∀ i, w849085 sc.n (a i))
    (J : ∀ i : w381627, w.w514595 sc' i.1.2 (w340002 i.1.1) (a i.1)) (w860269 : sc'.ω = sc.ω) (hn : sc'.n = sc.n)
    (hτ : sc'.τ = sc.τ) (hY : sc'.Y = sc.Y) (hε : w381627.card * sc'.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * w381627.card * sc'.e ≤ sc.e) (w415612 : Real.log (sc'.G / sc'.e) ≤ sc.T)
    (hN : (w381627.card : ℝ) ≤ Real.exp sc.T) (hG : (50 * w.w809109 * (w381627.card : ℝ) ^ 2 * sc.T) ^ 2 * sc'.G ≤ sc.G)
    (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (hX : ∀ γ, w369767 (X γ)) :
    w.w937997 sc a (fun γ => w.w623945 1 (X γ)) (w381257 Finset.univ fun γ => w.w897876 w381627 J γ (X γ))  := by
  classical
  obtain ⟨ω', n', T', e', τ', G', lo', Y', w613437, w258206, w658135, hT', w002358, he'0, w083123, w753010, w285096, w827815⟩ := sc'
  simp only at w860269 hn hτ hε he w415612 hG
  subst w860269 hn hτ
  obtain ⟨N, w902749⟩ : ∃ N, N = w381627.card := ⟨_, rfl⟩
  rw [← w902749] at hε he hN hG
  have hT := sc.w487912
  have w743664 := sc.w935568
  have hep := sc.w126749
  have he1 := sc.w174030
  have hΛ := sc.w659948
  have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.v304463
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w284840
  have w732275 : (1 : ℝ) ≤ G' := by linarith
  have w320740 : e' ≤ 1 := w083123.trans (by rw [div_le_one (by linarith)]; linarith)
  let y : ν → (L ≃ₐ[ℚ] L) → w.W.M.F := fun γ τ' =>
    if h : (γ, τ') ∈ w381627 then (J ⟨(γ, τ'), h⟩).Y (X γ) else 0
  let w501155 : ν → List (L ≃ₐ[ℚ] L) := fun γ =>
    (Finset.univ : Finset (L ≃ₐ[ℚ] L)).toList.filter fun τ' => decide ((γ, τ') ∈ w381627)
  let nm : List ν := (Finset.univ : Finset ν).toList.filter fun γ => decide (∃ τ', (γ, τ') ∈ w381627)
  let w137964 : ν → w.W.M.F := fun γ => w.w897876 w381627 J γ (X γ)
  have w844173 : ∀ γ τ', τ' ∈ w501155 γ → (γ, τ') ∈ w381627 := fun γ τ' h => by simpa [w501155] using h
  have w554019 : ∀ γ, (¬ ∃ τ', (γ, τ') ∈ w381627) → w501155 γ = [] := fun γ hγ =>
    List.filter_eq_nil_iff.2 fun τ' _ h => hγ ⟨τ', by simpa using h⟩
  have hxy : ∀ γ, w137964 γ = w381257 Finset.univ (y γ) := by
    intro γ
    show w.w897876 w381627 J γ (X γ) = _
    unfold w178017.w897876
    congr 1
    funext τ'
    simp only [y]
  have w660186 : ∀ γ, w137964 γ = ((w501155 γ).map (y γ)).foldr (· ⊞₂ ·) 0 := by
    intro γ
    rw [hxy γ]
    show ((Finset.univ.toList.map (y γ)).foldr (· ⊞₂ ·) 0) = _
    exact w949098 _ _ _ fun τ' _ h => dif_neg (by simpa using h)
  have hout : (w381257 Finset.univ fun γ => w.w897876 w381627 J γ (X γ)) = (nm.map w137964).foldr (· ⊞₂ ·) 0 := by
    show ((Finset.univ.toList.map w137964).foldr (· ⊞₂ ·) 0) = _
    exact w949098 _ _ _ fun γ _ hγ => by
      rw [w660186 γ, w554019 γ (by simpa using hγ)]; rfl
  have w850081 : ∀ γ, (w137964 γ).v463997 = 0 := fun γ => by
    rw [hxy γ]
    refine w.w648343 _ _ fun τ' _ => ?_
    by_cases h : (γ, τ') ∈ w381627
    · simp only [y, dif_pos h]; exact ((J _).w252960 _ (hX γ)).v463997
    · simp only [y, dif_neg h]; exact w560912.w745794
  have w574257 : (w381257 Finset.univ fun γ => w.w897876 w381627 J γ (X γ)).v463997 = 0 :=
    w.w648343 _ _ fun γ _ => w850081 γ
  rcases Nat.eq_zero_or_pos N with w595136 | hN1
  · have w372514 : w381627 = ∅ := Finset.card_eq_zero.1 (w902749 ▸ w595136)
    have hnm : nm = [] := List.filter_eq_nil_iff.2 fun γ _ h => by
      obtain ⟨τ', hτ'⟩ := of_decide_eq_true h
      simp [w372514] at hτ'
    rw [hout, hnm]
    exact w800769 w a hs (fun α => ha0 α (by simp [w372514])) _
  have w271105 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have w430989 : (0 : ℝ) < N := by linarith
  obtain ⟨w771462, w141110, w122053, w888862, w581829⟩ :=
    w959719.w718940 w110546 hdc w271105 hT w743664 hep he1 hΛ w732275 he'0 w320740 w415612 hN hG
  have w833458 : ∀ γ, (w501155 γ).length ≤ N := by
    intro γ
    rw [w771606, w902749]
    refine Finset.card_le_card_of_injOn (fun τ' => (γ, τ')) ?_ ?_
    · intro τ' hτ'; simpa using hτ'
    · intro a _ b _ h; exact (Prod.mk.inj h).2
  have hnm : nm.length ≤ N := by
    rw [w771606, w902749]
    calc _ ≤ (w381627.image Prod.fst).card := Finset.card_le_card (by
          intro γ hγ
          obtain ⟨τ', h⟩ := of_decide_eq_true (Finset.mem_filter.1 hγ).2
          exact Finset.mem_image.2 ⟨(γ, τ'), h, rfl⟩)
      _ ≤ w381627.card := Finset.card_image_le
  have hsum : (nm.map fun γ => ((w501155 γ).length : ℝ)).sum ≤ N := by
    rw [w462485, Finset.sum_map_toList]
    calc _ ≤ ∑ γ, ((w501155 γ).length : ℝ) := Finset.sum_le_sum fun γ _ => by
          split_ifs <;> first | exact le_rfl | positivity
      _ = ∑ γ, ∑ τ' : L ≃ₐ[ℚ] L, (if (γ, τ') ∈ w381627 then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [w771606, Finset.card_filter]
          push_cast
          refine Finset.sum_congr rfl fun τ' _ => ?_
          by_cases h : (γ, τ') ∈ w381627 <;> simp [h]
      _ = ∑ i : ν × (L ≃ₐ[ℚ] L), (if i ∈ w381627 then (1 : ℝ) else 0) := by
          rw [Fintype.sum_prod_type]
      _ = N := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, w902749]
  have w839668 : (nm.length : ℝ) ≤ N := by exact_mod_cast hnm
  have hinner : ∀ γ, w.v090508 (w137964 γ) (2 * (N * (G' + 2)))
      (N * G' + w.w809109 * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))
      ((w501155 γ).length * e' + 20 * N * (e' / N)) ∧
      sc.ω.w953472 (sc.e / (4 * N)) fun P => dist (w.v040221 P (w137964 γ))
        (((w501155 γ).map fun τ' => w.v040221 P (y γ τ')).foldr (· ⊞₂ ·) 0) ≤
          2 * ((w501155 γ).length * e') + 20 * N * (e' / N) + sc.e / (4 * N) := by
    intro γ
    obtain ⟨h1, h2⟩ := w959719.w531851 w (w501155 γ) (w833458 γ) hN1 (y γ) (fun _ => e') sc.ω hω
      (R₀ := G') (B₀ := G') (e₀ := e' / N) (e₁ := sc.e / (4 * N)) (S := N * (G' + 2))
      (fun τ' h => by simp only [y, dif_pos (w844173 γ τ' h)]; exact ((J _).w252960 _ (hX γ)).v463997)
      (fun τ' h => by simp only [y, dif_pos (w844173 γ τ' h)]; exact (J _).approx _ (hX γ))
      w732275 (by linarith) (div_pos he'0 w430989) (by rw [div_le_one w430989]; linarith) (by positivity) rfl w141110
    have hs : ((w501155 γ).map fun _ => e').sum = (w501155 γ).length * e' := by simp
    rw [hs] at h1 h2
    rw [w660186 γ]
    exact ⟨h1, h2⟩
  let f : ν → ℝ := fun γ => ((w501155 γ).length : ℝ) * e' + 20 * N * (e' / N)
  obtain ⟨w755786, w008207⟩ := w959719.w531851 w nm hnm hN1 w137964 f sc.ω hω
    (R₀ := 2 * (N * (G' + 2)))
    (B₀ := N * G' + w.w809109 * N * (N * (G' + 2)) * Real.log (2 * (N * (G' + 2)) / (e' / N)))
    (e₀ := e') (e₁ := sc.e / 4) (S := N * (2 * (N * (G' + 2)) + 2))
    (fun γ _ => w850081 γ) (fun γ _ => (hinner γ).1) (by nlinarith) w771462 he'0 w320740 (by positivity) rfl w122053
  have w739633 : 20 * (N : ℝ) * (e' / N) = 20 * e' := by field_simp
  have w654999 : (nm.map f).sum =
      (nm.map fun γ => ((w501155 γ).length : ℝ)).sum * e' + nm.length * (20 * N * (e' / N)) :=
    w904837 nm _ e' _
  have w190548 : (nm.map fun γ => ((w501155 γ).length : ℝ)).sum * e' ≤ N * e' :=
    mul_le_mul_of_nonneg_right hsum he'0.le
  have w049095 : (nm.length : ℝ) * e' ≤ N * e' := mul_le_mul_of_nonneg_right w839668 he'0.le
  have hNe : 0 ≤ (N : ℝ) * e' := by positivity
  have hq : (nm.length : ℝ) * (sc.e / (4 * N)) ≤ sc.e / 4 := by
    calc _ ≤ (N : ℝ) * (sc.e / (4 * N)) := mul_le_mul_of_nonneg_right w839668 (by positivity)
      _ = sc.e / 4 := by field_simp
  refine ⟨w574257, ?_, ?_⟩
  · rw [hout]
    refine w178017.v090508.mono w w755786 (by linarith) w581829 ?_
    rw [w654999, w739633]
    nlinarith
  have w599502 := v052466.w600634 (ω := sc.ω) (Finset.univ : Finset w381627) (fun _ => e')
    (fun i P => ∀ E : w131897 → ZMod ((P : ℕ) ^ sc.n),
      w.w625872 P sc.n sc.τ E (fun o => w136914 (w.v072991 i.1.2) (X i.1.1 o)) →
        dist (w.v040221 P ((J i).Y (X i.1.1))) (w.v886128.v439092 P sc.n (a i.1) E) ≤ e')
    fun i _ => (J i).names (X i.1.1) (hX _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← w902749] at w599502
  have w417449 := v052466.w600634 (ω := sc.ω) nm.toFinset (fun _ => sc.e / (4 * N))
    (fun γ P => dist (w.v040221 P (w137964 γ)) (((w501155 γ).map fun τ' => w.v040221 P (y γ τ')).foldr (· ⊞₂ ·) 0) ≤
      2 * ((w501155 γ).length * e') + 20 * N * (e' / N) + sc.e / (4 * N))
    fun γ _ => (hinner γ).2
  simp only [Finset.sum_const, nsmul_eq_mul] at w417449
  have w297175 : (nm.toFinset.card : ℝ) * (sc.e / (4 * N)) ≤ sc.e / 4 :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast List.toFinset_card_le nm) (by positivity)) hq
  refine v052466.w953472.mono (ω := sc.ω)
    (v052466.w953472.v873474 (ω := sc.ω) (v052466.w953472.v873474 (ω := sc.ω) w599502 w417449) w008207) (by linarith) ?_
  rintro P _ ⟨⟨hn, hi⟩, hm⟩ E hE
  have w413653 : ∀ i, w369767 (E i) := fun i => w883580.w684230 (by convert hE.1) i
  let c : ν → (L ≃ₐ[ℚ] L) → (w.A.res P).M.F := fun γ τ' =>
    if (γ, τ') ∈ w381627 then w.v886128.v439092 P sc.n (a (γ, τ')) (E (γ, τ')) else 0
  have hcin : ∀ γ, (w381257 Finset.univ (c γ)) = ((w501155 γ).map (c γ)).foldr (· ⊞₂ ·) 0 := by
    intro γ
    show ((Finset.univ.toList.map (c γ)).foldr (· ⊞₂ ·) 0) = _
    exact w949098 _ _ _ fun τ' _ h => if_neg (by simpa using h)
  have w765311 : (w381257 Finset.univ fun γ => ((w501155 γ).map (c γ)).foldr (· ⊞₂ ·) 0) =
      (nm.map fun γ => ((w501155 γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0 := by
    show ((Finset.univ.toList.map _).foldr (· ⊞₂ ·) 0) = _
    exact w949098 _ _ _ fun γ _ hγ => by rw [w554019 γ (by simpa using hγ)]; rfl
  have w621878 := w959719.w740334 w P sc.n a hs E (by convert hE.1) w381627 ha0
  have hcone : (w381257 Finset.univ fun i => w.v886128.v439092 P sc.n (a i) (E i)) =
      (nm.map fun γ => ((w501155 γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0 := by
    rw [← w765311, ← w621878]
    congr 1
    funext γ
    rw [← hcin γ]
    rfl
  rw [hout]
  suffices w578818 : dist (w.v040221 P ((nm.map w137964).foldr (· ⊞₂ ·) 0))
      ((nm.map fun γ => ((w501155 γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) ≤ sc.e by
    calc _ = dist (w.v040221 P ((nm.map w137964).foldr (· ⊞₂ ·) 0))
          ((nm.map fun γ => ((w501155 γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) := by
          congr 1
      _ ≤ sc.e := w578818
  have w549881 : ∀ γ τ', ∀ hl : (γ, τ') ∈ w381627,
      dist (w.v040221 P ((J ⟨(γ, τ'), hl⟩).Y (X γ))) (w.v886128.v439092 P sc.n (a (γ, τ')) (E (γ, τ'))) ≤ e' := by
    intro γ τ' hl
    refine hn ⟨(γ, τ'), hl⟩ (Finset.mem_univ _) (E (γ, τ')) ⟨w413653 (γ, τ'), ?_⟩
    have h1 := hE.2 γ τ'
    convert h1 using 4 with o
    exact congrArg (w.w293067 P sc.n) (w.w453859 τ' (X γ) o)
  have w220495 : ∀ γ ∈ nm, ∀ τ' ∈ w501155 γ, dist (w.v040221 P (y γ τ')) (c γ τ') ≤ e' := by
    intro γ _ τ' hτ'
    have hl := w844173 γ τ' hτ'
    have hy : y γ τ' = (J ⟨(γ, τ'), hl⟩).Y (X γ) := dif_pos hl
    have hc : c γ τ' = w.v886128.v439092 P sc.n (a (γ, τ')) (E (γ, τ')) := if_pos hl
    rw [hy, hc]
    exact w549881 γ τ' hl
  have hB : dist ((nm.map fun γ => ((w501155 γ).map fun τ' => w.v040221 P (y γ τ')).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0)
      ((nm.map fun γ => ((w501155 γ).map (c γ)).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) ≤
      (nm.map fun γ => ((w501155 γ).length : ℝ)).sum * e' + nm.length * 0 := by
    rw [← w904837]
    refine (w759057 _ _ _).trans (List.sum_le_sum fun γ hγ => ?_)
    refine (w759057 _ _ _).trans ?_
    calc ((w501155 γ).map fun τ' => dist (w.v040221 P (y γ τ')) (c γ τ')).sum ≤ ((w501155 γ).map fun _ => e').sum :=
          List.sum_le_sum fun τ' hτ' => w220495 γ hγ τ' hτ'
      _ = ((w501155 γ).length : ℝ) * e' + 0 := by simp
  have hA : dist ((nm.map fun γ => w.v040221 P (w137964 γ)).foldr (· ⊞₂ ·) 0)
      ((nm.map fun γ => ((w501155 γ).map fun τ' => w.v040221 P (y γ τ')).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) ≤
      (nm.map fun γ => ((w501155 γ).length : ℝ)).sum * (2 * e') + nm.length * (20 * e' + sc.e / (4 * N)) := by
    rw [← w904837]
    refine (w759057 _ _ _).trans (List.sum_le_sum fun γ hγ => ?_)
    have := hi γ (List.mem_toFinset.2 hγ)
    rw [w739633] at this
    linarith
  calc _ ≤ _ := dist_triangle4 _ ((nm.map fun γ => w.v040221 P (w137964 γ)).foldr (· ⊞₂ ·) 0)
        ((nm.map fun γ => ((w501155 γ).map fun τ' => w.v040221 P (y γ τ')).foldr (· ⊞₂ ·) 0).foldr (· ⊞₂ ·) 0) _
    _ ≤ (2 * (nm.map f).sum + 20 * N * e' + sc.e / 4) +
        ((nm.map fun γ => ((w501155 γ).length : ℝ)).sum * (2 * e') + nm.length * (20 * e' + sc.e / (4 * N))) +
        ((nm.map fun γ => ((w501155 γ).length : ℝ)).sum * e' + nm.length * 0) := add_le_add (add_le_add hm hA) hB
    _ ≤ sc.e := by
        rw [w654999, w739633]
        nlinarith

end w178017

end w883580.Field.v690086
