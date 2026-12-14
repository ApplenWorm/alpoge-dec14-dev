module
public import P.M58996
public import P.M94726
public import P.M43883
public import P.M47207
public import P.M66120
public import P.M09597
public import P.M17572
public import P.M92508
public import P.M50030
public import P.M63367
public import P.M08107
public import P.M68863
public import P.M22460
public import P.M81169
public import P.M35367

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w207951
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w883580.Cone


variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem w245290 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (i : ℕ) : w485894 p (w883580.v036057 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem w024589 {m : ℕ} {E V : w131897 → ZMod (p ^ m)} (hE : w369767 (v908891 E V)) {i : ℕ} (hi : i < m) :
    w369767 (v908891 (w117678 p i ∘ E) (w117678 p i ∘ V)) := by
  have h := w369767.v182645 (w369767.w993734 hE) (i := fun α : Fin 2 => (α, (⟨i, hi⟩ : Fin m)))
    (fun α β h => (Prod.ext_iff.1 h).1)
  refine w644385.1 ?_
  convert h using 1
  funext ω α
  fin_cases α <;> rfl

theorem w762155 {e f : w131897 → ZMod p} (hE : w369767 (v908891 e f)) {b : ZMod p} (hb : b ≠ 0) (k : ZMod p) :
    w369767 fun ω => b * e ω + k * f ω := by
  have h := w075803.w550942.w440379 (E := ![e, f]) (α := 0) (γ := 1) (w369767.w224264 hE) (by decide)
    (Ne.isUnit hb) k
  simpa using w369767.v122109 h 0

variable {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {a c : ℕ → ℝ → ℝ≥0} {E₁ E₂ : w131897 → ZMod (p ^ (n + 1))}

theorem w685478 (ha : w849085 (n + 1) a) (hc : w849085 n c) (hE : w369767 (v908891 E₁ E₂))
    (β κ : (ZMod (p ^ (n + 1)))ˣ) :
    2 * ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (a (m + 1) - c m)) (w883580.v036057 p (a (m + 1) - c m)) ≤
      dist (w255659 S (n + 1) a E₁ ⊞₂ w255659 S (n + 1) c E₂)
        (w255659 S (n + 1) a (fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω) ⊞₂ w255659 S (n + 1) c E₂) ^ 2 := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.w868376
  obtain ⟨A, hA⟩ := ha.2.1
  set ϱ : ℝ≥0 := A + 1 with w409864
  have w041845 : ∀ μ ∈ v383305 p, a 0 μ ≤ ϱ := fun μ _ => (hA 0 μ).trans (le_add_of_nonneg_right zero_le_one)
  have hc1 : w849085 (n + 1) c := ⟨hc.1, hc.2.1, hc.2.2.1, fun m hm => hc.2.2.2 m (by omega)⟩
  set T : w131897 → ZMod p := w117678 p n ∘ E₂ with hT
  set R : w131897 → ZMod (p ^ n) := v040221 p n ∘ E₂ with hR
  set V : w131897 → ZMod (p ^ (n + 1)) := fun ω => w108591 n (T ω) (R ω) with hV
  set L : w131897 → ZMod (p ^ (n + 1)) := fun ω => β * E₁ ω + (p : ZMod (p ^ (n + 1))) * κ * E₂ ω with hL
  set L' : w131897 → ZMod (p ^ (n + 1)) := fun ω => (β : ZMod (p ^ (n + 1))) * E₁ ω + κ * V ω with hL'
  set F : W.M.F := ϱ • w851296 W T with hF
  set w563048 := w255659 S (n + 1) a E₁ with hPa
  set w719490 := w255659 S (n + 1) c E₂ with hPc
  set w015256 := w255659 S (n + 1) a L with w556777
  set w952741 := w255659 S (n + 1) a L' with w583733
  have w400209 : w369767 E₁ := hE.v206528
  have w238992 : w369767 E₂ := hE.snd
  have w689350 := w432124 (n := n) hE
  have w282053 := w731769 (n := n) hE β κ
  have w780259 := w764151 (n := n) hE
  have w000959 : w369767 T := w689350.snd
  have w286941 : w369767 R := w689350.v206528.snd
  have w406998 : w369767 V := w780259.snd
  have w161208 : w369767 L := (w695525.w440379 hE β _).v206528
  have w284019 : w369767 L' := w282053.v206528.v206528
  have w005887 : ∀ {Γ : Type} {Z : w131897 → Γ} {x y : W.M.F}, v050344 Z x → v050344 Z y → v050344 Z (x ⊞₂ y) :=
    fun hx hy g hg => by rw [w497732, hx g hg, hy g hg]
  have w607470 : v050344 E₁ w563048 := (w005909 S ha).eqv.v062926 w400209
  have w992264 : v050344 R w719490 := (w761562 S hc (Nat.le_succ n) w238992).1
  have w009948 : v050344 L w015256 := (w005909 S ha).eqv.v062926 w161208
  have w722511 : v050344 L' w952741 := (w005909 S ha).eqv.v062926 w284019
  have w461042 : v050344 T F := ((w236607 (W := W)).eqv.smul ϱ).v062926 w000959
  have w824006 : w521195 F := ((w236607 (W := W)).eqv.smul ϱ |>.v062926 w000959) |> fun _ => (w236607.w252960 T w000959).smul ϱ
  have w087633 : w521195 w563048 := (w005909 S ha).w252960 E₁ w400209
  have w691428 : w521195 w719490 := (w005909 S hc1).w252960 E₂ w238992
  have w457865 : w704569 E₁ (v908891 E₁ R) := fun _ _ h => congrArg Prod.fst h
  have w791846 : w704569 R (v908891 E₁ R) := fun _ _ h => congrArg Prod.snd h
  have w346639 : w704569 L (v908891 E₁ R) := w737878 _ _
  have w987657 : w704569 T E₂ := fun _ _ h => by simp only [hT, Function.comp_apply, h]
  have w627880 : w704569 R E₂ := fun _ _ h => by simp only [hR, Function.comp_apply, h]
  have w208135 : w704569 L' (v908891 L' T) := fun _ _ h => congrArg Prod.fst h
  have w311469 : w704569 T (v908891 L' T) := fun _ _ h => congrArg Prod.snd h
  have w370630 : Indep T (v908891 E₁ R) := w689350.v255836.symm
  have w332714 : Indep R (v908891 L' T) := w282053.v255836.symm
  have w345163 : Indep L T := w689350.v255836.mono w346639 fun _ _ h => h
  have d0 : dist (F ⊞₂ (w563048 ⊞₂ w719490)) (F ⊞₂ (w015256 ⊞₂ w719490)) = dist (w563048 ⊞₂ w719490) (w015256 ⊞₂ w719490) :=
    (w408906 w370630 w824006 w461042 (w005887 (w607470.mono w457865) (w992264.mono w791846)) (w005887 (w009948.mono w346639) (w992264.mono w791846))).1
  have w507285 : F ⊞₂ (w563048 ⊞₂ w719490) = w563048 ⊞₂ (F ⊞₂ w719490) := by
    rw [(w408906 w370630 w824006 w461042 (w607470.mono w457865) (w992264.mono w791846)).2, w661912 F w563048,
      ← (w408906 hE.v255836 w087633 w607470 (w461042.mono w987657) (w992264.mono w627880)).2]
  have w257914 : (fun ω => L ω + (κ : ZMod (p ^ (n + 1))) * ((T ω).val : ZMod (p ^ (n + 1)))) = L' := by
    funext ω
    simp only [hL, hL', hV, w108591]
    rw [show (p : ZMod (p ^ (n + 1))) * κ * E₂ ω = κ * ((p : ZMod (p ^ (n + 1))) * E₂ ω) by ring, w152819]
    simp only [hR, Function.comp_apply]
    ring
  have shift : w015256 ⊞₂ F = w952741 ⊞₂ F := by
    have h := w465249 S (fun t : ZMod p => (κ : ZMod (p ^ (n + 1))) * (t.val : ZMod (p ^ (n + 1)))) ha w041845 w161208 w345163
    rw [w257914] at h
    exact h.symm
  have w002764 : F ⊞₂ (w015256 ⊞₂ w719490) = w952741 ⊞₂ (F ⊞₂ w719490) := by
    rw [(w408906 w370630 w824006 w461042 (w009948.mono w346639) (w992264.mono w791846)).2, w661912 F w015256, shift]
    have h1 := (w408906 w332714 w691428 w992264 (w461042.mono w311469) (w722511.mono w208135)).2
    calc (w952741 ⊞₂ F) ⊞₂ w719490 = w719490 ⊞₂ (F ⊞₂ w952741) := by rw [w661912, w661912 w952741 F]
      _ = (w719490 ⊞₂ F) ⊞₂ w952741 := h1
      _ = w952741 ⊞₂ (F ⊞₂ w719490) := by rw [w661912, w661912        w719490 F]
  set w674276 : ℕ → ℝ → ℝ≥0 := fun i => if i = 0 then (fun _ => ϱ) else w883580.v036057 p (c (i - 1)) with w932671
  have w591162 : ∀ i, w485894 p (w674276 i) := by
    intro i
    rcases i with _ | i
    · simp only [w932671, ite_true]
      exact ⟨measurable_const, ⟨ϱ, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩
    · simp only [w932671, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      exact w245290 hc i
  have w458103 : w117678 p 0 ∘ V = T := funext fun ω => w545532 _ _
  have w107553 : w467582 p n ∘ V = R := funext fun ω => w533023 _ _
  have w345130 : ∀ i, w117678 p (i + 1) ∘ V = w117678 p i ∘ R := fun i => funext fun ω => by
    simp only [Function.comp_apply, hV]
    rw [← w935323, w533023]
  have w904687 : w369767 fun ω α => ![E₁, V] α ω := w369767.w224264 w780259
  obtain ⟨𝒦, w209780⟩ := w904035 D w904687
  have w141667 : F ⊞₂ w901719 D n (fun i => w883580.v036057 p (c i)) R = w901719 D (n + 1) w674276 V := by
    have hb : ∀ i < n + 1, D.w173384 (w674276 i) (w117678 p i ∘ V) ∈ 𝒦 := fun i hi => by
      simpa using w209780.w173384 (w591162 i) 1 i hi
    unfold w901719
    rw [w368836.w179350 w209780.flat hb, w458103]
    congr 1
    · simp only [hF, w932671, ite_true]
      rw [show (fun _ : ℝ => ϱ) = ϱ • (fun _ : ℝ => (1 : ℝ≥0)) by funext; simp,
        v873289.smul D (γ := fun _ => 1) ⟨measurable_const, ⟨1, by rintro _ ⟨μ, -, rfl⟩; simp⟩⟩ w000959]
      rw [show (fun _ : ℝ => (1 : ℝ≥0)) = 1 from rfl, D.one T w000959]
    · refine w660159 fun i _ => ?_
      rw [w345130 i]
      simp [w932671]
  have w573077 : w719490 = w255659 S n c R := (w761562 S hc (Nat.le_succ n) w238992).2
  have w243141 : Indep T R := (Indep.mono w689350.v255836 w791846 fun _ _ h => h).symm
  have w331443 : v050344 R (w255659 S n c R) := by rw [← w573077]; exact w992264
  have nb := w368836.w433596 w243141 w824006 w461042 (w027643 w286941).2 w331443
    ((w309439 (D := D) (w245290 hc)).eqv.v062926 w286941) ((n : ℝ≥0) / ϱ) (w784825 S hc w286941)
  have e1 : w532075 W (n + 1) V = ((n : ℝ≥0) / ϱ) • F ⊞₂ w532075 W n R := by
    rw [(w760382 w406998).1, w458103, w107553, hF, smul_smul, div_mul_cancel₀ _ (by positivity : ϱ ≠ 0)]
  have n1 : w080701.w623087 (w532075 W (n + 1) V) (F ⊞₂ w719490) (w901719 D (n + 1) w674276 V) := by
    rw [e1, w573077, ← w141667]
    exact nb
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : p.Prime).one_lt⟩
  set g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![(β : ZMod (p ^ (n + 1))), (κ : ZMod (p ^ (n + 1))); 0, 1]
    with hg
  set g₁ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![1, 0; 0, 1] with hg₁
  have w924294 : IsUnit g := (Matrix.isUnit_iff_isUnit_det _).2 (by simp [hg, Matrix.det_fin_two_of])
  have w895077 : IsUnit g₁ := (Matrix.isUnit_iff_isUnit_det _).2 (by simp [hg₁, Matrix.det_fin_two_of])
  have w473521 : v957874 (g 0) ![E₁, V] = L' := by funext ω; simp [v957874, Fin.sum_univ_two, hg, hL']
  have w972570 : v957874 (g 1) ![E₁, V] = V := by funext ω; simp [v957874, Fin.sum_univ_two, hg]
  have w721259 : v957874 (g₁ 0) ![E₁, V] = E₁ := by funext ω; simp [v957874, Fin.sum_univ_two, hg₁]
  have w829395 : v957874 (g₁ 1) ![E₁, V] = V := by funext ω; simp [v957874, Fin.sum_univ_two, hg₁]
  have w829236 : w117678 p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by simp [w117678]
  have w073851 : w117678 p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by simp [w117678, ZMod.val_one]
  have w761923 : ∀ i, w020511 i (g 0) ![E₁, V] = fun ω => w117678 p 0 (β : ZMod (p ^ (n + 1))) * w117678 p i (E₁ ω) +
      w117678 p 0 (κ : ZMod (p ^ (n + 1))) * w117678 p i (V ω) := by
    intro i; funext ω; simp [w020511, v957874, Fin.sum_univ_two, hg]
  have w841245 : ∀ i, w020511 i (g 1) ![E₁, V] = w117678 p i ∘ V := by
    intro i; funext ω; simp [w020511, v957874, Fin.sum_univ_two, hg, w829236, w073851]
  have w287407 : ∀ i, w020511 i (g₁ 0) ![E₁, V] = w117678 p i ∘ E₁ := by
    intro i; funext ω; simp [w020511, v957874, Fin.sum_univ_two, hg₁, w829236, w073851]
  have w860466 : ∀ i, w020511 i (g₁ 1) ![E₁, V] = w117678 p i ∘ V := by
    intro i; funext ω; simp [w020511, v957874, Fin.sum_univ_two, hg₁, w829236, w073851]
  have w372420 : w704569 T V := fun ω ω' h => by
    have := congrArg (w117678 p 0) h
    simpa [hV, w545532] using this
  have w883665 : w704569 R V := fun ω ω' h => by
    have := congrArg (w467582 p n) h
    simpa [hV, w533023] using this
  have w249025 : v050344 V (F ⊞₂ w719490) := w005887 (w461042.mono w372420) (w992264.mono w883665)
  set γ : Fin 2 → ℕ → ℝ → ℝ≥0 := ![fun i => w883580.v036057 p (a i), w674276] with w228540
  have hγ : ∀ α i, w485894 p (γ α i) := by
    intro α i
    fin_cases α
    · exact w245290 ha i
    · exact w591162 i
  have w137440 := w667821 w904687 g w924294 γ hγ ![w952741, F ⊞₂ w719490]
    (by intro α; fin_cases α
        · simpa [w473521] using w722511
        · simpa [w972570] using w249025)
    (by intro α; fin_cases α
        · simpa [w473521, w228540] using w784825 S ha w284019
        · simpa [w972570, w228540] using n1) hp
  have w040329 := w667821 w904687 g₁ w895077 γ hγ ![w563048, F ⊞₂ w719490]
    (by intro α; fin_cases α
        · simpa [w721259] using w607470
        · simpa [w829395] using w249025)
    (by intro α; fin_cases α
        · simpa [w721259, w228540] using w784825 S ha w400209
        · simpa [w829395, w228540] using n1) hp
  rw [w352282.w540025, w352282.w540025] at w040329 w137440
  simp only [w761923, w841245, w287407, w860466, w228540, Matrix.cons_val_zero, Matrix.cons_val_one] at w040329 w137440
  set Y := w381257 (Finset.range (n + 1)) (fun i => D.w173384 (w883580.v036057 p (a i)) (w117678 p i ∘ E₁)) ⊞₂
    w381257 (Finset.range (n + 1)) (fun i => D.w173384 (w674276 i) (w117678 p i ∘ V)) with hY
  set Y' := w381257 (Finset.range (n + 1)) (fun i => D.w173384 (w883580.v036057 p (a i)) fun ω =>
      w117678 p 0 (β : ZMod (p ^ (n + 1))) * w117678 p i (E₁ ω) + w117678 p 0 (κ : ZMod (p ^ (n + 1))) * w117678 p i (V ω)) ⊞₂
    w381257 (Finset.range (n + 1)) (fun i => D.w173384 (w674276 i) (w117678 p i ∘ V)) with hY'
  obtain ⟨B, hB⟩ := w369767.w763413 w904687
  obtain ⟨w264715, w224517, -, -, -, w451517⟩ := w713188 (W := W) w904687 hB
  have w044747 : ∀ (s : Finset ℕ) (u : ℕ → W.M.F), (∀ i ∈ s, w560912.w746031 (w075987 W (n + 1) ![E₁, V]) w264715 (u i)) →
      w560912.w746031 (w075987 W (n + 1) ![E₁, V]) w264715 (w381257 s u) := by
    intro s u hu
    unfold w381257
    have key : ∀ l : List ℕ, (∀ i ∈ l, w560912.w746031 (w075987 W (n + 1) ![E₁, V]) w264715 (u i)) →
        w560912.w746031 (w075987 W (n + 1) ![E₁, V]) w264715 ((l.map u).foldr (· ⊞₂ ·) 0) := by
      intro l
      induction l with
      | nil => intro _; simpa using w224517.w426290 w224517.w472739 0
      | cons x l ih =>
        intro h
        simp only [List.map_cons, List.foldr_cons]
        exact w224517.w867545 (h x (by simp)) (ih fun i hi => h i (by simp [hi]))
    exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)
  have w935660 : ∀ i < n + 1, ∀ (δ : ℝ → ℝ≥0), w485894 p δ → ∀ f : w131897 → ZMod p, w369767 f →
      w704569 f (fun ω α => w117678 p i (![E₁, V] α ω)) →
      w560912.w746031 (w075987 W (n + 1) ![E₁, V]) w264715 (D.w173384 δ f) :=
    fun i hi δ hδ f hf hfo => w451517 i hi _ (((D.w228972 hδ).eqv.v062926 hf).mono hfo)
  have w050440 : ∀ i < n + 1, w369767 (v908891 (w117678 p i ∘ E₁) (w117678 p i ∘ V)) := fun i hi => w024589 w780259 hi
  have w679678 : ∀ i, w704569 (w117678 p i ∘ E₁) (fun ω α => w117678 p i (![E₁, V] α ω)) := fun i ω ω' h => by
    simpa using congrFun h 0
  have w883291 : ∀ i, w704569 (w117678 p i ∘ V) (fun ω α => w117678 p i (![E₁, V] α ω)) := fun i ω ω' h => by
    simpa using congrFun h 1
  have w265551 : ∀ i (b k : ZMod p), w704569 (fun ω => b * w117678 p i (E₁ ω) + k * w117678 p i (V ω))
      (fun ω α => w117678 p i (![E₁, V] α ω)) := fun i b k ω ω' h => by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    simp only [h0, h1]
  have w730600 : w560912.w746031 (w075987 W (n + 1) ![E₁, V]) w264715
      (w381257 (Finset.range (n + 1)) fun i => D.w173384 (w674276 i) (w117678 p i ∘ V)) :=
    w044747 _ _ fun i hi => w935660 i (Finset.mem_range.1 hi) _ (w591162 i) _ (w050440 i (Finset.mem_range.1 hi)).snd (w883291 i)
  have kY : w560912.w746031 (w075987 W (n + 1) ![E₁, V]) w264715 Y :=
    w224517.w867545 (w044747 _ _ fun i hi => w935660 i (Finset.mem_range.1 hi) _ (w245290 ha i) _
      (w050440 i (Finset.mem_range.1 hi)).v206528 (w679678 i)) w730600
  have w747313 : w560912.w746031 (w075987 W (n + 1) ![E₁, V]) w264715 Y' :=
    w224517.w867545 (w044747 _ _ fun i hi => w935660 i (Finset.mem_range.1 hi) _ (w245290 ha i) _
      (w762155 (w050440 i (Finset.mem_range.1 hi)) (w361925 β) _) (w265551 i _ _)) w730600
  have w492105 : w831518 (w075987 W (n + 1) ![E₁, V]) (w563048 ⊞₂ (F ⊞₂ w719490)) (w952741 ⊞₂ (F ⊞₂ w719490)) = dist Y Y' := by
    rw [w040329.w271828, w226878, w137440.w271828, w226878, w377324 w224517 kY w747313]
  have key : dist Y Y' ^ 2 =
      ∑ i ∈ Finset.range (n + 1), 2 * ∫ μ, ((w883580.v036057 p (a i) μ - w674276 i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m :=
    w613085 D w780259 (w361925 β) (w361925 κ) (w245290 ha) w591162
  have arith : ∑ i ∈ Finset.range (n + 1), 2 * ∫ μ, ((w883580.v036057 p (a i) μ - w674276 i μ : ℝ≥0) : ℝ) ^ 2 ∂D.m =
      2 * ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (a (m + 1) - c m)) (w883580.v036057 p (a (m + 1) - c m)) := by
    rw [v873289.w288990 D hp, Finset.sum_range_succ', Finset.mul_sum]
    have h0 : ∫ μ, ((w883580.v036057 p (a 0) μ - w674276 0 μ : ℝ≥0) : ℝ) ^ 2 ∂w099946 p = 0 := by
      have : ∀ μ, w883580.v036057 p (a 0) μ - w674276 0 μ = 0 := fun μ => by
        simp only [w932671, ite_true]
        exact tsub_eq_zero_of_le ((Set.indicator_le_self _ _ μ).trans
          ((hA 0 μ).trans (le_add_of_nonneg_right zero_le_one)))
      simp [this]
    rw [h0, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    unfold w025060
    congr 1
    funext μ
    simp only [w932671, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    by_cases h : μ ∈ v383305 p
    · simp [w883580.v036057, Set.indicator_of_mem h, sq]
    · simp [w883580.v036057, Set.indicator_of_notMem h]
  have hd : dist Y Y' ≤ dist (w563048 ⊞₂ (F ⊞₂ w719490)) (w952741 ⊞₂ (F ⊞₂ w719490)) := w492105 ▸ w710531 _ _ _
  calc 2 * ∑ m ∈ Finset.range n, w025060 p (w883580.v036057 p (a (m + 1) - c m)) (w883580.v036057 p (a (m + 1) - c m))
      = dist Y Y' ^ 2 := by rw [key, arith]
    _ ≤ dist (w563048 ⊞₂ (F ⊞₂ w719490)) (w952741 ⊞₂ (F ⊞₂ w719490)) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
    _ = dist (w563048 ⊞₂ w719490) (w015256 ⊞₂ w719490) ^ 2 := by rw [← w507285, ← w002764, d0]

end w883580.w207951
