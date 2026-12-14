module
public import P.M19182
public import P.M30483
public import P.M04957
public import P.M60849
public import P.M43700
public import P.M43750
public import P.M88789
public import P.M76719
public import P.M01095
public import P.M51302
public import P.M42796
public import P.M78862
public import P.M02582
public import P.M35012

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace w883580.Field.v690086.w564933
open w357961 w357961.w080701 w903466 w883580.Field w883580 w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w797619 (n : ℕ) : w849085 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem w390263 {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε ε' : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)} {V : ν → w131897 → 𝓞 L} (h : w.w356504 P n ε E V)
    (hε : ε ≤ ε') : w.w356504 P n ε' E V :=
  ⟨h.1, fun α τ' => (h.2 α τ').trans hε⟩

theorem w703134 {sc : w816080} {P : Nat.Primes} (hP : P ∈ sc.ω.S) {q : ℕ} [NeZero q] {d : ℕ} (hd : 1 ≤ d)
    (h : 10 * (d : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q) :
    (d : ℝ) * ((P : ℕ) ^ sc.n : ℕ) / q ≤ sc.τ / 4 ∧ (P : ℕ) ^ sc.n ≤ q := by
  have w768970 : (P : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have w462571 : ((P : ℝ)) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 w768970 _
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hτ := sc.w282656
  have hτ1 : sc.τ ≤ 1 := by
    have h1 := sc.w840497
    have he := sc.w174030
    have hT := sc.w487912
    have he0 := sc.w126749
    have w251178 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]
      have : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have : (sc.e / sc.T) ^ 4 ≤ 1 := pow_le_one₀ (div_nonneg he0.le (by linarith)) w251178
    linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have w597482 : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := pow_nonneg hP0 _
  push_cast
  constructor
  · rw [div_le_iff₀ hq]
    nlinarith
  · have : ((P : ℝ)) ^ sc.n ≤ q := by nlinarith
    exact_mod_cast this

theorem w150073 {sc : w816080} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc β q a) {X : w131897 → w778835 w.D q} (hX : w369767 X) :
    w.w937997 sc (w408918 β fun _ : Unit => a) (fun _ => w.w623945 1 X) (J.Y X) := by
  classical
  have he : sc.e ≤ 1 / 10 := by
    have h1 := sc.w174030
    have hT := sc.w487912
    have : 1 / sc.T ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  refine ⟨w178017.w223076.v463997 w J.tow223076 hX, J.approx X hX, ?_⟩
  refine v052466.w953472.mono sc.ω (J.names X hX) he fun P _ hP E hE => ?_
  have hu : w369767 (E ((), β)) :=
    @w684230 _ _ (@instDecidableEqProd _ _ (fun a b => Classical.propDecidable (a = b))
      (fun a b => Classical.propDecidable (a = b))) _ _ _ hE.1 ((), β)
  have w400209 : w.w625872 P sc.n sc.τ (E ((), β)) (fun o => w136914 (w.v072991 β) (X o)) := by
    refine ⟨hu, ?_⟩
    have h2 := hE.2 () β
    have e : ∀ o, β • w.w623945 1 X o = w136914 (w.v072991 β) (X o) := fun o => (w.w453859 β X o).symm
    simpa only [e] using h2
  have w266278 := w.w171611 β P sc.n (b := fun _ : Unit => a) (fun _ => J.w321324) E hE.1
  change dist _ (w.v886128.v896483 P sc.n _ E) ≤ _
  rw [w266278]
  rw [Finset.univ_unique]
  simp only [w381257, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, w360789]
  exact hP _ w400209


theorem w277245 (sc sc' : w816080) (w399353 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hτ' : sc'.τ ≤ sc.τ)
    (w414016 : sc.T ≤ sc'.T) (hc : w.w809109 ≤ sc.T) (w681963 : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (w083123 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.w809109 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G)
    (w463900 : Real.log (sc.G / sc.e) ≤ sc'.T) {M : ℕ} [NeZero M] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.w464112 sc M a) {Y : w131897 → w778835 w.D M} (hY : w369767 Y) :
    w.w937997 sc' (fun i : Unit × (L ≃ₐ[ℚ] L) => a i.2) (fun _ => w.w623945 1 Y) (w.w713064 J Y) := by
  classical
  have w110546 : 1 ≤ Fintype.card w.D := by rw [w.v462080]; exact Module.finrank_pos
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w949725.w242273
  have hcard : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card ≤ Fintype.card w.D := by
    rw [Finset.card_univ, w.v462080, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have w879478 := sc.w487912
  have w743664 := sc.w935568
  have he0 := sc.w126749
  have w396909 : ∀ τ₀ : L ≃ₐ[ℚ] L, ∃ ζ : w.w223076 sc'.ω τ₀ M sc'.n (a τ₀) sc.G sc.G sc.e sc'.τ sc.e,
      ζ.Y = (J τ₀).Y := fun τ₀ => by
    rw [w399353, hn']
    exact w178017.w223076.mono w (J τ₀).tow223076 le_rfl le_rfl le_rfl hτ' le_rfl
  choose ζ hζ using w396909
  have w167635 : w.w713064 J Y = w381257 Finset.univ fun τ₀ => (ζ τ₀).Y Y := by
    simp only [w178017.w713064, hζ]
  rw [w167635]
  have hN' : (Fintype.card w.D : ℝ) ≤ Real.exp sc'.T := by
    have := Real.add_one_le_exp sc'.T
    linarith
  have hG : 50 * w.w809109 * ((Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc'.T * sc.G ≤ sc'.G := by
    have hN2 : ((Fintype.card w.D : ℕ) : ℝ) ^ 2 ≤ ((Fintype.card w.D : ℝ) + 2) ^ 2 := by
      have : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      nlinarith
    have w671926 : 0 ≤ 50 * w.w809109 := by linarith
    have w691485 : 0 ≤ sc'.T * sc.G := mul_nonneg (by linarith) (by linarith)
    calc 50 * w.w809109 * ((Fintype.card w.D : ℕ) : ℝ) ^ 2 * sc'.T * sc.G
        = (50 * w.w809109 * ((Fintype.card w.D : ℕ) : ℝ) ^ 2) * (sc'.T * sc.G) := by ring
      _ ≤ (50 * w.w809109 * ((Fintype.card w.D : ℝ) + 2) ^ 2) * (sc'.T * sc.G) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN2 w671926) w691485
      _ = 50 * w.w809109 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G := by ring
      _ ≤ sc'.G := hG'
  have w660186 : w.w231743 sc'.ω := by rw [w399353]; exact (J 1).w131364
  have hst : ∀ α : Unit × (L ≃ₐ[ℚ] L), w849085 sc'.n (a α.2) := fun α => by
    rw [hn']; exact (J α.2).w321324
  have ha0 : ∀ α : Unit × (L ≃ₐ[ℚ] L), (∀ i ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), ((), i) ≠ α) →
      a α.2 = 0 := fun α h => absurd rfl (h α.2 (Finset.mem_univ _))
  exact w178017.w789799 w (sc := sc') (ν := Unit) (ι := L ≃ₐ[ℚ] L) Finset.univ
    (N := Fintype.card w.D) hcard w110546 (fun τ₀ => ((), τ₀)) (fun i _ j _ h => congrArg Prod.snd h)
    (fun i => a i.2) ha0 hst (q := fun _ => M) (G₀ := sc.G) (e₀ := sc.e) (ε₀ := sc.e) ζ w660186 he0.le
    (fun _ => Y) (fun _ _ => hY) (fun _ => w.w623945 1 Y) (fun _ _ => rfl) he0 w083123 w681963 (by linarith) w463900 hN' hG

end w883580.Field.v690086.w564933

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field w883580

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w178017.w943301 (sc : w816080) (hc : w.w809109 ≤ sc.T) (hlo : 1 < sc.lo)
    {β : L ≃ₐ[ℚ] L} {b : ℕ → ℝ → ℝ≥0} {w255117 v' q : ℕ} [NeZero w255117] [NeZero v'] [NeZero q] (hq : q = w255117 * v')
    (JB : w.w514595 sc β q b) (w170529 : w.w514595 sc β w255117 b) (X : w131897 → w778835 w.D q) (hX : w369767 X) :
    dist (JB.Y X ⊞₂ w851296 w.W (fun o => w625435 w255117 v' (X o)))
      (w170529.Y (fun o => w035907 w255117 (X o)) ⊞₂ w851296 w.W (fun o => w625435 w255117 v' (X o))) ≤ 50 * sc.e := by
  classical
  have w094685 : w255117 = 1 * w255117 * 1 := by ring
  obtain ⟨w800715, htop, hind⟩ :=
    w250976.1 (w790740 (m0 := 1) (M := w255117) (v₁ := 1) w094685 hq hX)
  have hd : 1 ≤ Fintype.card w.D := by rw [w.v462080]; exact Module.finrank_pos
  have hx := w564933.w150073 w w170529 w800715
  have hx' := w564933.w150073 w JB hX
  refine w.w689362 JB.w131364 hc (ν := Unit) (a := w408918 β fun _ => b) ?_ ?_ hx hx' htop.1 htop ?_
    (fun _ c => (w255117 : 𝓞 L) * w136914 (w.v072991 1) c) (m := 1) one_pos (by exact_mod_cast hlo) ?_ ?_
  · intro i
    unfold w408918
    split_ifs
    · exact JB.w321324
    · exact w564933.w797619 _
  · intro i k μ
    unfold w408918
    split_ifs
    · exact JB.le_one k μ
    · simp
  · rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have w004919 : (1 : ℝ) ≤ w255117 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne w255117)
    have w961853 : (0 : ℝ) < v' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne v')
    have w573381 : (v' : ℝ) ≤ q := by
      rw [hq]; push_cast; nlinarith
    have hl := Real.log_le_log w961853 w573381
    have hlq := JB.w221366
    have w743664 := sc.w935568
    have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hl hD
    push_cast at this ⊢
    linarith
  · intro _
    have h0 : ∀ t, ¬ (w.w623945 1 X t ≠ ((1 : ℕ) : 𝓞 L) * w.w623945 1 (fun o => w035907 w255117 (X o)) t +
        (w255117 : 𝓞 L) * w136914 (w.v072991 1) (w625435 w255117 v' (X t))) := fun t => by
      simp only [ne_eq, not_not, Nat.cast_one, one_mul]
      exact w564933.w190330 hq (w.v072991 1) (X t)
    have hτ := sc.w282656
    have hp : v780494 (fun t => w.w623945 1 X t ≠ ((1 : ℕ) : 𝓞 L) * w.w623945 1 (fun o => w035907 w255117 (X o)) t +
        (w255117 : 𝓞 L) * w136914 (w.v072991 1) (w625435 w255117 v' (X t))) = 0 := by
      simp only [v780494, h0, Set.setOf_false, measureReal_empty]
    rw [hp]
    linarith
  · intro P hP
    obtain ⟨hr, w158248⟩ := w564933.w703134 hP (q := w255117) hd w170529.hat
    obtain ⟨E, hE, hI⟩ := w564933.w632481 w (JB.w131364 hP) sc.n w158248 w800715 htop.1 hind
    exact ⟨E, w564933.w390263 w hE hr, hI⟩

theorem w178017.w477943 (sc sc₁ sc' : w816080) (g : w566519) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T)
    (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G) (hlo : sc₁.lo = sc.lo) (hY : sc₁.Y = sc.Y)
    (hc : w.w809109 ≤ sc.T) (w414016 : sc.T ≤ sc'.T) (w399353 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (w888618 : sc'.lo = sc.lo) (hY' : sc'.Y = sc.Y)
    (hτ' : sc'.τ ≤ sc.τ) (w681963 : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (w083123 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.w809109 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (w463900 : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (w785716 : v298554 g Lp) (iA w563421 : ℕ) (w050955 : iA ≤ w563421) (htA : w563421 ≤ g.K) {w255117 : ℕ} [NeZero w255117]
    (w046396 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * w255117)
    (w412579 : w.w514595 sc₁ 1 w255117 (g.w771401 iA w563421)) (w170529 : w.w514595 sc σ w255117 (w785716.w114037 iA))
    (Y : w131897 → w778835 w.D w255117) (w388665 : w369767 Y) :
    w.w937997 sc' (fun i : Unit × (L ≃ₐ[ℚ] L) => (w148808 σ (g.w368565 iA w563421) (w785716.w924992 iA) i.2).w321324)
      (fun _ => w.w623945 1 Y) (w412579.Y Y ⊞₂ w170529.Y Y) := by
  exact w564933.w028925 w sc sc₁ sc' g h1 hω hT he hτ hG hlo hY hc w414016 w399353 hn' w888618 hY' hτ' w681963 w083123
    hG' w463900 σ w785716 iA w563421 w050955 htA w046396 w412579 w170529 Y w388665

theorem w178017.w938324 (sc sc₁ sc' : w816080) (g : w566519) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω)
    (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G) (hlo : sc₁.lo = sc.lo)
    (hY : sc₁.Y = sc.Y) (hc : w.w809109 ≤ sc.T) (w414016 : sc.T ≤ sc'.T) (w399353 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n)
    (w888618 : sc'.lo = sc.lo)
    (hY' : sc'.Y = sc.Y) (hτ' : sc'.τ ≤ sc.τ) (w681963 : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (w083123 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.w809109 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (w463900 : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (w785716 : v298554 g Lp) (iA w563421 : ℕ) (w050955 : iA ≤ w563421) (htA : w563421 ≤ g.K)
    {m0 M v₁ v' w255117 q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] [NeZero w255117] [NeZero q]
    (hA : w255117 = m0 * M * v₁) (hq : q = w255117 * v') (hm0 : (m0 : ℝ) ≤ w.w809109) (hclo : w.w809109 < sc.lo)
    (w046396 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * M)
    (w412579 : w.w514595 sc₁ 1 w255117 (g.w771401 iA w563421)) (w170529 : w.w514595 sc σ w255117 (w785716.w114037 iA))
    (J : w.w464112 sc M (fun τ' => (w148808 σ (g.w368565 iA w563421) (w785716.w924992 iA) τ').w321324))
    (X : w131897 → w778835 w.D q) (hX : w369767 X) :
    dist ((w412579.Y (fun o => w035907 w255117 (X o)) ⊞₂ w170529.Y (fun o => w035907 w255117 (X o))) ⊞₂
        w851296 w.W (fun o => w050270 m0 M v₁ w255117 (X o)))
      (w.w713064 J (fun o => w645413 m0 M (X o)) ⊞₂ w851296 w.W (fun o => w050270 m0 M v₁ w255117 (X o))) ≤ 50 * sc'.e := by
  classical
  obtain ⟨hmid, w469651, hind⟩ := w250976.1 (w675494 hA hq hX)
  obtain ⟨w800715, -, -⟩ := w250976.1 (w790740 hA hq hX)
  have hd : 1 ≤ Fintype.card w.D := by rw [w.v462080]; exact Module.finrank_pos
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  have w912459 : (1 : ℝ) ≤ m0 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m0)
  have w583857 : (1 : ℝ) ≤ v₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne v₁)
  have w753010 := sc'.w282656
  have hMq : (M : ℝ) ≤ w255117 := by
    have h1 : (1 : ℝ) ≤ m0 * v₁ := one_le_mul_of_one_le_of_one_le w912459 w583857
    rw [hA]; push_cast; nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ M)]
  have w556763 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * w255117 :=
    w046396.trans (mul_le_mul_of_nonneg_left hMq w753010.le)
  have hx := w564933.w277245 w sc sc' w399353 hn' hτ' w414016 hc w681963 w083123 hG' w463900 J hmid
  have hx' := w.w477943 sc sc₁ sc' g h1 hω hT he hτ hG hlo hY hc w414016 w399353 hn' w888618 hY' hτ' w681963 w083123 hG' w463900
    σ w785716 iA w563421 w050955 htA w556763 w412579 w170529 (fun o => w035907 w255117 (X o)) w800715
  have w054648 : w.w231743 sc'.ω := by rw [w399353, ← hω]; exact w412579.w131364
  have w251034 : w.w809109 ≤ sc'.T := hc.trans w414016
  refine w.w689362 w054648 w251034 (ν := Unit)
    (a := fun i => (w148808 σ (g.w368565 iA w563421) (w785716.w924992 iA) i.2).w321324) ?_
    (fun i k μ => (J i.2).le_one k μ) hx hx' w469651.1 w469651 ?_ (fun _ c => w945806 (w.v072991 1) m0 M c) (m := m0)
    (Nat.pos_of_ne_zero (NeZero.ne m0)) (by rw [w888618]; linarith) ?_ ?_
  · intro i
    rw [hn']
    exact (J i.2).w321324
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hvm : (v₁ : ℝ) * m0 ≤ w255117 := by
      rw [hA]; push_cast
      nlinarith [mul_le_mul_of_nonneg_left hM1 (by positivity : (0 : ℝ) ≤ v₁ * m0)]
    have hl : Real.log v₁ + Real.log m0 ≤ Real.log w255117 := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) hvm
    have hlq := w412579.w221366
    rw [hT] at hlq
    have w743664 := sc'.w935568
    have hD : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hl hD
    nlinarith
  · intro _
    have h0 : ∀ t, ¬ (w.w623945 1 (fun o => w035907 w255117 (X o)) t ≠ (m0 : 𝓞 L) * w.w623945 1 (fun o => w645413 m0 M (X o)) t +
        w945806 (w.v072991 1) m0 M (w050270 m0 M v₁ w255117 (X t))) := fun t => by
      simp only [ne_eq, not_not]
      exact w616145 hA hq (w.v072991 1) (X t)
    have hp : v780494 (fun t => w.w623945 1 (fun o => w035907 w255117 (X o)) t ≠ (m0 : 𝓞 L) *
        w.w623945 1 (fun o => w645413 m0 M (X o)) t + w945806 (w.v072991 1) m0 M (w050270 m0 M v₁ w255117 (X t))) = 0 := by
      simp only [v780494, h0, Set.setOf_false, measureReal_empty]
    rw [hp]
    linarith
  · intro P hP
    have w171581 : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * M := by rw [hY', hn']; exact w046396
    obtain ⟨hr, w158248⟩ := w564933.w703134 hP (q := M) hd w171581
    obtain ⟨E, hE, hI⟩ := w564933.w632481 w (w054648 hP) sc'.n w158248 hmid w469651.1 hind
    exact ⟨E, w564933.w390263 w hE hr, hI⟩

end w883580.Field.v690086
