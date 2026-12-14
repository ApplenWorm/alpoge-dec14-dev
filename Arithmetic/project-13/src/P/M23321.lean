import P.M74285

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

namespace w967288

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n : ℕ}

def v812463 {N : ℕ} (E : w131897 → Fin (n + 1) → ZMod N) (T : Finset (Fin (n + 1))) : w131897 → T → ZMod N :=
  fun ω b => E ω b

theorem w133732 {N : ℕ} [NeZero N] {Δ : Type} {E : w131897 → Fin (n + 1) → ZMod N} {Z : w131897 → Δ}
    (hE : w369767 E)
    (w478534 : Indep E Z) {T : Finset (Fin (n + 1))} {b : Fin (n + 1)} (hb : b ∉ T) :
    Indep (fun ω => E ω b) (v908891 (v812463 E T) Z) :=
  w426155 (w369767.w589678 (E := fun α ω => E ω α) hE (i := fun t : T => t.1) fun t h =>
      hb (h ▸ t.2))
    (w478534.mono (fun _ _ e => congrArg (fun f : Fin (n + 1) → ZMod N => (f b, fun t : T => f t)) e)
        fun _ _ e => e)

theorem w009163 {N : ℕ} [NeZero N] {E : w131897 → Fin (n + 1) → ZMod N} (hE : w369767 E) (i : Fin n)
    (v : ℤ) :
    w369767 (w927146 E i v) := by
  let f : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e
        e' => by
      funext a
      by_cases ha : a = i <;> simp [ha]
      ring
  have hs : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne'
  have hf : Function.Surjective f := fun u => by
    refine ⟨fun b => (Fin.snoc u 0 : Fin (n + 1) → ZMod N) b -
      if b = i.castSucc then v * (Fin.snoc u 0 : Fin (n + 1) → ZMod N) i.succ else 0, ?_⟩
    funext a
    by_cases ha : a = i <;> simp [f, ha, hs, Fin.castSucc_inj]
  exact hE.comp (w904530 f hf)

variable {l : ℝ≥0} {η : ℝ} {D : v873289 W}

theorem w951780 (L : w057328 D η l) (w484628 : w080701.w478944 p η l) {j : ℕ} (hj : j ≤ n)
    {E : w131897 → ZMod (p ^ n)}
    (hE : w369767 E) : w521195 (w170394 η l • (L.G j).up n E) ∧ v050344 E (w170394 η l • (L.G j).up n E) :=
  have h := ((L.good j).w649889 w484628 hj).1
  ⟨(h.w252960 E hE).smul _, w979112 (h.eqv.v062926 hE) _⟩

theorem w880023 (w714486 : w922211) (w544361 : w092033) (L : w057328 D η l) {k : ℕ}
    {c : Fin k → ℤ}
    {E : w131897 → Fin (n + 1) → ZMod (p ^ n)} {Δ : Type} {Z : w131897 → Δ} {y : Fin k → W.M.F}
    (J : Fin n → W.M.F)
    (w513829 : ∀ a, J a = w170394 η l • (L.G (n - a)).up n fun ω => E ω a.castSucc)
    (w484628 : w080701.w478944 p η l)
    (hc : Function.Injective fun a => (c a : ZMod p)) (hE : w369767 E) (w478534 : Indep E Z)
    (hy : ∀ v, v050344 Z (y v))
    (T : Finset (Fin n)) : w512847 p c (fun v => w381257 T J ⊞₂ y v) 0 =
        (k : ℝ≥0) • w381257 T J ⊞₂ w512847 p c y 0 := by
  have hunif : ∀ b : Fin (n + 1), w369767 fun ω => E ω b :=
      fun b => w369767.v122109 (E := fun α ω => E ω α) hE b
  have w812727 : ∀ a, w521195 (J a) ∧ v050344 (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [w513829]; exact w951780 L w484628 (Nat.sub_le n a) (hunif _)
  have hind : w380137 fun a (ω : w131897) => E ω (Fin.castSucc a) :=
    (w834876.1 (w369767.v182645 (E := fun α ω => E ω α) hE (Fin.castSucc_injective n))).2
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
        (by rw [map_intCast, map_intCast]; exact h))
  induction T using Finset.induction_on with
  | empty => simp [w381257]
  | insert a T ha ih =>
    have hi : Indep (fun ω => E ω a.castSucc) (v908891 (v812463 E (T.image Fin.castSucc)) Z) :=
      w133732 hE w478534 (by simpa [Fin.castSucc_inj] using ha)
    have hT : v050344 (v908891 (v812463 E (T.image Fin.castSucc)) Z) (w381257 T J) :=
        (w140289 _).1.w381257 fun b hb =>
      (w812727 b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1
          ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
    have hy' : ∀ v, v050344 (v908891 (v812463 E (T.image Fin.castSucc)) Z) (y v) := fun v =>
      (hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2
    have hH : v050344 (v908891 (v812463 E (T.image Fin.castSucc)) Z) (w512847 p c y 0) := w118409 hc' hy' 0
    rw [w714486 hind (fun b => w812727 b) (Finset.mem_insert_self a T), Finset.erase_insert ha]
    simp only [fun v => (w408906 hi (w812727 a).1 (w812727 a).2 hT (hy' v)).2.symm]
    rw [w513829 a, w544361 L w484628 (Nat.sub_le n a) hc (hunif _) hi (fun v => w005887 hT (hy' v)) _ 0,
        ih, w658576,
      mul_smul, ← w513829 a]
    exact (w408906 hi ((w812727 a).1.smul k) (w979112 (w812727 a).2 k) (w979112 hT k) hH).2

end w967288

open w967288 in
theorem w047168 (w714486 : w922211) (w544361 : w092033) (w551480 : w127799) :
    w967288 := by
  intro p _ _ W _ n k l t η Δ D L c E Z y i w484628 ht hη hk hlk hc hE w478534 hy
  have hunif : ∀ b : Fin (n + 1), w369767 fun ω => E ω b :=
      fun b => w369767.v122109 (E := fun α ω => E ω α) hE b
  have w660186 := i.isLt
  obtain ⟨O, hO⟩ : ∃ O : Finset (Fin n), ∀ a, a ∈ O ↔ a ≠ i ∧ (a : ℕ) ≠ i + 1 :=
    ⟨Finset.univ.filter fun a => a ≠ i ∧ (a : ℕ) ≠ i + 1, fun a => by simp⟩
  have hsucc : i.succ ∉ O.image Fin.castSucc := by
    simp only [Finset.mem_image, hO, not_exists, not_and]
    intro a ha e
    exact ha.2 (by simpa [Fin.ext_iff] using e)
  have hcast : i.castSucc ∉ insert i.succ (O.image Fin.castSucc) := by
    simp only [Finset.mem_insert, Finset.mem_image, hO, not_or, not_exists, not_and]
    exact ⟨(Fin.castSucc_lt_succ : i.castSucc < i.succ).ne, fun a ha e =>
        ha.1 (Fin.castSucc_injective n e)⟩
  have h₁₂ : Indep (fun ω => E ω i.castSucc)
      (v908891 (fun ω => E ω i.succ) (v908891 (v812463 E (O.image Fin.castSucc)) Z)) :=
    (w133732 hE w478534 hcast).mono (fun _ _ e => e) fun _ _ e =>
      Prod.ext (congrFun (Prod.ext_iff.1 e).1 ⟨i.succ, Finset.mem_insert_self _ _⟩)
        (Prod.ext (funext fun b => congrFun (Prod.ext_iff.1 e).1 ⟨b, Finset.mem_insert_of_mem b.2⟩)
          (Prod.ext_iff.1 e).2)
  have hind : Indep (v908891 (fun ω => E ω i.castSucc) fun ω => E ω i.succ)
      (v908891 (v812463 E (O.image Fin.castSucc)) Z) := (h₁₂.v084743 (w133732 hE w478534 hsucc)).1
  have w974735 : w369767 (v908891 (fun ω => E ω i.castSucc) fun ω => E ω i.succ) :=
    w250976.2 ⟨hunif _, hunif _, h₁₂.mono (fun _ _ e => e) fun _ _ e => (Prod.ext_iff.1 e).1⟩
  obtain ⟨x, hx⟩ : ∃ x : ℤ → W.M.F, ∀ s, x s = w170394 η l • (L.G (n - (i + 1) + 1)).up n
      (v642264 (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) s) ⊞₂
        w170394 η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := ⟨_, fun _ => rfl⟩
  obtain ⟨J, w513829⟩ : ∃ J : Fin n → W.M.F, ∀ a, J a = w170394 η l • (L.G (n - a)).up n fun ω =>
      E ω a.castSucc :=
    ⟨_, fun _ => rfl⟩
  have w812727 : ∀ a, w521195 (J a) ∧ v050344 (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [w513829]; exact w951780 L w484628 (Nat.sub_le n a) (hunif _)
  have w588089 : v050344 (v908891 (v812463 E (O.image Fin.castSucc)) Z) (w381257 O J) :=
      (w140289 _).1.w381257 fun b hb =>
    (w812727 b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1
        ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
  have hln : ∀ v : ℤ, (fun ω => w927146 E i v ω i) =
      v642264 (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v :=
    fun v => by funext ω; simp [w927146, v642264]
  have w941451 : ∀ v, v050344 (v908891 (fun ω => E ω i.castSucc) fun ω => E ω i.succ) (x v) := fun v => by
    have hS := ((w834876 (E := fun a ω => w927146 E i v ω a)).1 (w009163 hE i v)).1 i
    rw [hln] at hS
    rw [hx]
    refine w005887 ((w951780 L w484628 (by omega) hS).2.mono fun ω ω' e => ?_)
      ((w951780 L w484628 (by omega) (hunif _)).2.mono fun _ _ e => (Prod.ext_iff.1 e).2)
    simp only [v642264, v908891, Prod.mk.injEq] at e ⊢
    rw [e.1, e.2]
  have hsplit : ∀ v : ℤ, w521195 (x v) ∧ w078492 L n (w927146 E i v) = x v ⊞₂ w381257 O J := fun v => by
    obtain ⟨hS, w691372⟩ := (w834876 (E := fun a ω => w927146 E i v ω a)).1 (w009163 hE i v)
    obtain ⟨w990159, w353089⟩ : ∃ w990159 : Fin n → W.M.F, w990159 = fun a : Fin n =>
        w170394 η l • (L.G (n - a)).up n fun ω => w927146 E i v ω a :=
      ⟨_, rfl⟩
    have hm : ∀ a, w521195 (w990159 a) ∧ v050344 (fun ω => w927146 E i v ω a) (w990159 a) := fun a => by
      rw [w353089]; exact w951780 L w484628 (Nat.sub_le n a) (hS a)
    obtain ⟨𝒦, w209780, hmem, hN⟩ := w525773 w691372 hm
    have w557973 : w078492 L n (w927146 E i v) = w381257 Finset.univ w990159 := by rw [w353089]; rfl
    have hon : w990159 i = w170394 η l • (L.G (n - (i + 1) + 1)).up n
        (v642264 (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v) := by
      rw [w353089]; dsimp only
      rw [hln, show n - (↑i + 1) + 1 = n - ↑i by omega]
    have w494166 : w381257 O w990159 = w381257 O J := by
      simp only [w381257]
      congr 1
      refine List.map_congr_left fun a ha => ?_
      rw [w353089, w513829]
      simp [w927146, ((hO a).1 (Finset.mem_toList.1 ha)).1]
    rw [w557973, w714486 w691372 hm (Finset.mem_univ i)]
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · have hi' : (⟨i + 1, h⟩ : Fin n) ∈ Finset.univ.erase i :=
        Finset.mem_erase.2 ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      have w220781 : (Finset.univ.erase i).erase ⟨i + 1, h⟩ = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO, ne_eq, Fin.ext_iff]
        tauto
      have w560890 : w990159 ⟨i + 1, h⟩ = w170394 η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := by
        rw [w353089]
        simp only [w927146, show (⟨i + 1, h⟩ : Fin n) ≠ i by simp [Fin.ext_iff], ↓reduceIte]
        rfl
      have hxv : x v = w990159 i ⊞₂ w990159 ⟨i + 1, h⟩ := by rw [hx, hon, w560890]
      refine ⟨hxv ▸ hN _ (w209780.box _ (hmem i) _ (hmem _)), ?_⟩
      rw [w714486 w691372 hm hi', ← w062227.v084743 w209780 (hmem i) (hmem _)
        (w848504.w381257 ⟨w209780.zero, w209780.smul, w209780.box⟩ fun a _ => hmem a), w220781, w494166, hxv]
    · have w220781 : Finset.univ.erase i = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO]
        exact ⟨fun ha => ⟨ha, by have := a.isLt; omega⟩, And.left⟩
      have hxv : x v = w990159 i := by
        rw [hx, ← hon, show n - (↑i + 1) = 0 by omega, L.zero]
        simp only [w583508.up, w903466.v171606, w360789]
      exact ⟨hxv ▸ hN _ (hmem i), by rw [w220781, w494166, hxv]⟩
  have w036682 : ∀ (v : ℤ) (w : W.M.F), v050344 Z w → w078492 L n (w927146 E i v) ⊞₂ w =
      x v ⊞₂ (w381257 O J ⊞₂ w) :=
    fun v w hw => by
      rw [(hsplit v).2]
      exact (w408906 hind (hsplit v).1 (w941451 v) w588089
          (hw.mono fun _ _ e => (Prod.ext_iff.1 e).2)).2.symm
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
        (by rw [map_intCast, map_intCast]; exact h))
  have hH : v050344 Z (w512847 p c y 0) := w118409 hc' hy 0
  have w687878 : ∀ v, v050344 (v908891 (v812463 E (O.image Fin.castSucc)) Z) (w381257 O J ⊞₂ y v) := fun v =>
    w005887 w588089 ((hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2)
  have w286148 := w551480 L w484628 (by omega) hk hc w974735 hind w687878 hx 0
  have w532320 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [show (fun v => w078492 L n (w927146 E i (c v)) ⊞₂ y v) = fun v =>
      x (c v) ⊞₂ (w381257 O J ⊞₂ y v) from
      funext fun v => w036682 _ _ (hy v), w286148.1,
          w880023 w714486 w544361 L J w513829 w484628 hc hE w478534 hy O,
    w036682 0 _ (w979112 hH _), w658576, w658576, smul_smul, inv_mul_cancel₀ w532320, one_smul]
  refine (w933315 _ _ _ _).trans ?_
  rw [dist_self, add_zero,
    show x 0 = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • x 0 by
      rw [smul_smul, inv_mul_cancel₀ w532320, one_smul], w889043,
    NNReal.coe_inv, NNReal.coe_natCast]
  have w942730 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have w430726 : η * t ^ 2 ≤ 1 := by
    calc η * t ^ 2 ≤ t⁻¹ ^ 2 * t ^ 2 := by gcongr
      _ = 1 := by field_simp
  have hsq : dist (w512847 p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ^ 2 * t ^ 2 ≤ (2 * k) ^ 2 := by
    rw [w286148.2, v579514, lo]
    have w596823 : (l : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ l.2 hlk 2
    calc (((l : ℝ) * (1 + η / 2)) ^ 2 - ((l : ℝ) * (1 - η / 4)) ^ 2) * t ^ 2 =
          ((l : ℝ) ^ 2 * (η * t ^ 2)) * (3 / 2 + 3 * η / 16) := by ring
      _ ≤ ((l : ℝ) ^ 2 * 1) * 2 := mul_le_mul (mul_le_mul_of_nonneg_left w430726 (sq_nonneg _))
          (by linarith [w484628.w173977]) (by linarith [w484628.w512593]) (by positivity)
      _ ≤ (2 * k) ^ 2 := by nlinarith
  have w223204 : dist (w512847 p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ≤ 2 * k / t := by
    rw [le_div_iff₀ ht]
    nlinarith [dist_nonneg (x := w512847 p c (fun v => x (c v)) 0) (y := (k : ℝ≥0) • x 0)]
  calc (k : ℝ)⁻¹ * dist (w512847 p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ≤ (k : ℝ)⁻¹ * (2 * k / t) :=
        mul_le_mul_of_nonneg_left w223204 (by positivity)
    _ = 2 / t := by field_simp

end w439130.E.w999802

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

namespace w697349

theorem w377017 {X σ : Type} [MetricSpace X] [w903466 X] [v767560 X] (s : Finset σ)
    (x y : σ → X) :
    dist (w381257 s x) (w381257 s y) ≤ ∑ a ∈ s, dist (x a) (y a) := by
  rw [w381257, w381257, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

theorem w779989 {k N : ℕ} [NeZero N] {E : w131897 → Fin k → ZMod N} (hE : w369767 E) (a : Fin k) :
    w369767 fun ω => E ω a :=
  hE.comp (w904530 (Pi.evalAddMonoidHom (fun _ => ZMod N) a)
    fun y => ⟨Pi.single a y, by simp⟩)

theorem w009163 {n N : ℕ} [NeZero N] {E : w131897 → Fin (n + 1) → ZMod N} (hE : w369767 E) (i : Fin n)
    (v : ℤ) :
    w369767 (w927146 E i v) := by
  let φ : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e
        e' => by
      funext a
      by_cases h : a = i
      · simp [h]
        ring
      · simp [h]
  have ne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ (i := i)).ne'
  have surj : Function.Surjective φ := fun y => by
    let y' : Fin (n + 1) → ZMod N := Fin.snoc (α := fun _ => ZMod N) y 0
    refine ⟨fun b => y' b - if b = i.castSucc then v * y' i.succ else 0, funext fun a => ?_⟩
    by_cases ha : a = i
    · subst ha
      simp [φ, y', ne, Fin.snoc_castSucc]
    · simp [φ, y', ha, Fin.snoc_castSucc]
  exact hE.comp (w904530 φ surj)

theorem w842474 {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (w513829 : 1 < J) (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (w423175 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have h2 : (1 : ℝ) < J ^ 45 := one_lt_pow₀ w513829 (by norm_num)
      have h3 : (2 : ℝ) ≤ q (b + 1) := by exact_mod_cast w423175 (b + 1)
      exact_mod_cast (by nlinarith : (q (b + 1) : ℝ) < q b)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | rfl
    · exact step.trans (ih h (by omega))
    · exact step

theorem w544296 {n : ℕ} {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : v887503 n q) {J : ℝ} (w513829 : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (w423175 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a ≠ b)
    (ha : a ≤ n)
    (hb : b ≤ n) : c.name a ≠ c.name b := by
  intro h
  have e : q a - 2 = q b - 2 := congrArg Prod.fst h
  have := w423175 a
  have := w423175 b
  rcases Nat.lt_or_gt_of_ne hab with h' | h'
  · have := w842474 w513829 hq w423175 h' hb
    omega
  · have := w842474 w513829 hq w423175 h' ha
    omega

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense]

theorem w137775 {n : ℕ} {l : ℝ≥0} {η : ℝ} {D : v873289 W} (L : w057328 D η l)
    (h : w080701.w478944 p η l)
    {F : w131897 → Fin n → ZMod (p ^ n)} (hF : w369767 F) (g : w328301) : g • w078492 L n F =
        w078492 L n (w205776 g F) := by
  rw [w078492, w078492, w093033]
  refine congrArg _ (funext fun a => ?_)
  rw [smul_comm, ((L.good (n - a)).w649889 h (Nat.sub_le n a)).1.eqv g _ (w779989 hF a)]
  rfl

theorem w041430 {n : ℕ} {l θ R : ℝ≥0} {t J η : ℝ} {D : v873289 W} (L : w057328 D η l)
    (h : w080701.w478944 p η l) (hN : w626514 p n l θ R t J) {j : ℕ} (hj : j ≤ n)
    {A C : w131897 → ZMod (p ^ n)}
    (hA : w369767 A) (hC : w369767 C) (hτ : v780494 (fun ω => A ω ≠ C ω) ≤ 2 * J⁻¹ ^ 3) :
    dist (w170394 η l • (L.G j).up n A) (w170394 η l • (L.G j).up n C) ≤ 1 / 2 := by
  have r := (L.good j).w649889 h hj
  have w513829 : 16 ≤ J := by nlinarith [hN.w536605.2.1, hN.w536605.2.2]
  have hi : J⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) w513829
  have w802658 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have w551961 : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
  have hτ2 : 2 * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have := pow_le_pow_left₀ w802658 hi 3
    norm_num at this ⊢
    linarith
  have m := w963759 (w315389 r.1.eqv (w170394 η l)) (v171196.1 (r.2.2.1.smul (w170394 η l))) hA hC hτ hτ2
  have hcard : Real.log (Fintype.card (ZMod (p ^ n))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    exact hN.w536605.1.trans hN.w536605.2.2
  have hlo : (w170394 η l : ℝ) ≤ l := by
    rw [w170394, Real.coe_toNNReal']
    refine max_le ?_ l.2
    unfold lo
    nlinarith [h.w512593, l.2]
  have hsq : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log
      (Fintype.card (ZMod (p ^ n)))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by gcongr)
  have f := hN.w176568
  have s0 := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  have s1 := Real.sqrt_nonneg
    (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ n))))
  have w702372 : (0 : ℝ) ≤ w170394 η l := NNReal.coe_nonneg _
  nlinarith [mul_le_mul hlo hsq s1 l.2]

end w697349

theorem w374683 : w697349 := by
  intro p _ _ W _ n l θ R t J η δ D L q _ c I u i v E hN hP hq w423175 hI hu hA w573381 hE w653040
  have w513829 : 16 ≤ J := by nlinarith [hN.w536605.2.1, hN.w536605.2.2]
  have hJ1 : (1 : ℝ) < J := by linarith
  have hi1 : (i : ℕ) + 1 ≤ n := i.2
  have w764872 := (c.w076362 i).1
  have w108215 := (c.w076362 i).2
  set g := (c.box i).g v with hg
  have w994600 : Renaming g.1 I := by
    refine ((c.box i).w876644 v).mono ?_
    rw [w764872, w108215]
    exact Finset.insert_subset_iff.2 ⟨hI i i.2.le, Finset.singleton_subset_iff.2 (hI (i + 1) hi1)⟩
  have hfix : ∀ a : Fin n, a ≠ i → w205776 g (c.X a) = c.X a := by
    intro a ha
    by_cases ha' : (a : ℕ) = i + 1
    · have := (c.box i).w188252 v
      rw [w108215] at this
      rcases a with ⟨a, w158765⟩
      simp only at ha'
      subst ha'
      exact this
    · refine Renaming.w238273 ((c.box i).w876644 v) ?_ (w542097 _ _)
      rw [w764872, w108215, Finset.disjoint_singleton_right]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨w697349.w544296 c hJ1 hq w423175 (fun e => ha (Fin.ext e)) a.2.le i.2.le,
        w697349.w544296 c hJ1 hq w423175 ha' a.2.le hi1⟩
  have w711106 : w205776 g (c.X i) = v156606 (c.X i) fun ω => (v : ℤ) * w136914 (c.X (i + 1)) ω := by
    have := (c.box i).w315688 v
    rw [w764872, w108215] at this
    exact this
  have w984185 : ∀ a : ℕ, a ≤ n → w704569 (c.X a) (w886509 I) := fun a ha =>
    w046331.w945478 ((w542097 _ _).mono
      (Finset.coe_subset.2 (Finset.singleton_subset_iff.2 (hI a ha))))
  have hXs : ∀ {k : ℕ} (f : Fin k → ℕ), (∀ a, f a ≤ n) →
      w704569 (fun ω a => w398963 (p ^ n) (w136914 (c.X (f a))) ω) (w886509 I) := fun f hf ω ω' e =>
    funext fun a => by
      show ((w136914 (c.X (f a)) ω : ℤ) : ZMod (p ^ n)) = ((w136914 (c.X (f a)) ω' : ℤ) : ZMod (p ^ n))
      rw [w136914, w136914, w984185 _ (hf a) ω ω' e]
  have hB : w369767 (w927146 E i v) := w697349.w009163 hE i v
  have hBI : Indep (w927146 E i v) (w886509 I) :=
    w181844.w838602 w653040 fun ω ω' e => by unfold w927146; rw [e]
  have w806241 : w704569 (w886509 I) (w205776 g⁻¹ (w886509 I)) := by
    have d : w704569 (w205776 g (w886509 I)) (w886509 I) :=
      w046331.w945478 (w063112.w482408 w994600 fun ω ω' e =>
        funext fun m => e m (Finset.mem_coe.2 m.2))
    simpa only [w037094] using w894829.w276712 d g⁻¹
  have hF : w369767 (w205776 g⁻¹ (w927146 E i v)) := hB.w205776 g⁻¹
  have hFI : Indep (w205776 g⁻¹ (w927146 E i v)) (w886509 I) := w181844.w667195 (hBI.w205776 g⁻¹) w806241
  set F' : w131897 → Fin n → ZMod (p ^ n) := fun ω a =>
      w205776 g⁻¹ (w927146 E i v) ω a + w398963 _ (w136914 (c.X a)) ω with w499349
  have hF' : w369767 F' := (w181844.shift hF hFI (hXs Fin.val fun a => a.2.le)).1
  have key := hA _ hF hFI
  rw [← _root_.dist_smul g, w497732, w497732, w697349.w137775 L hP hF' g,
      w697349.w137775 L hP hF g,
    w857777] at key
  have hC : ∀ ω a, w205776 g F' ω a = w927146 E i v ω a + w398963 _ (w136914 (w205776 g (c.X a))) ω := fun ω a => by
    rw [← congrFun (congrFun (w857777 g (w927146 E i v)) ω) a]
    rfl
  have hAU : w369767 (w927146 (fun ω a => E ω a + w398963 _ (w136914 (c.X a)) ω) i v) :=
    w697349.w009163 (w181844.shift hE w653040
        (hXs Fin.val fun a => Nat.lt_succ_iff.1 a.2)).1 i v
  have hAC : ∀ a, a ≠ i → (fun ω => w927146 (fun ω a => E ω a + w398963 _ (w136914 (c.X a)) ω) i v ω a) =
      fun ω => w205776 g F' ω a := fun a ha => funext fun ω => by
    rw [hC, hfix a ha]
    simp [w927146, ha]
  have w713276 : c.name i ≠ c.name (i + 1) := w697349.w544296 c hJ1 hq w423175 (by omega) i.2.le hi1
  have hind : Indep (c.X i) fun ω => (v : ℤ) * w136914 (c.X (i + 1)) ω :=
    w181844.w667195 (v724198.w545128 w713276) fun ω ω' e => by simp only [w136914, e]
  have w069565 := w401992 (v724198.w333730 (w423175 i) _) hind (m := v * q (i + 1)) fun ω => by
    have hlt := ZMod.val_lt (c.X (i + 1) ω)
    simp only [w136914]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    gcongr
  have w000881 : ∀ ω, w927146 (fun ω a => E ω a + w398963 _ (w136914 (c.X a)) ω) i v ω i ≠ w205776 g F' ω i →
      w136914 (v156606 (c.X i) fun ω => (v : ℤ) * w136914 (c.X (i + 1)) ω) ω ≠ w136914 (c.X i) ω + (v : ℤ) * w136914
               (c.X (i + 1)) ω := by
    intro ω w713276 heq
    apply w713276
    rw [hC, w711106]
    have e1 : w136914 (c.X (i.castSucc : ℕ)) ω = w136914 (c.X i) ω := rfl
    have e2 : w136914 (c.X (i.succ : ℕ)) ω = w136914 (c.X (i + 1)) ω := rfl
    simp only [w927146, w398963, heq]
    push_cast
    rw [e1, e2]
    ring
  have bound : ((v : ℝ) * q (i + 1)) / q i ≤ 2 * J⁻¹ ^ 3 := by
    have w751579 : (0 : ℝ) < q i := by
      have := w423175 i
      exact_mod_cast (by omega : 0 < q i)
    have w094685 := hq i i.2
    have w632629 : 0 < J := by linarith
    have w802658 : 0 ≤ J⁻¹ := inv_nonneg.2 w632629.le
    have w750101 : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ1.le
    have h5 : J⁻¹ ^ 5 ≤ 2 * J⁻¹ ^ 3 := by
      have := pow_le_pow_of_le_one w802658 w750101 (by norm_num : 3 ≤ 5)
      have := pow_nonneg w802658 3
      linarith
    have e : J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) = q (i + 1) * J ^ 40 := by
      field_simp
    rw [div_le_iff₀ w751579]
    calc (v : ℝ) * q (i + 1) ≤ q (i + 1) * J ^ 40 := by
          rw [mul_comm]
          gcongr
      _ = J⁻¹ ^ 5 * ((q (i + 1) : ℝ) * J ^ 45) := e.symm
      _ ≤ J⁻¹ ^ 5 * q i := by gcongr
      _ ≤ 2 * J⁻¹ ^ 3 * q i := by gcongr
  have hτ := (w181844.w344807 w000881).trans (w069565.trans bound)
  refine (dist_triangle _ (w078492 L n (w205776 g F') ⊞₂ g • u) _).trans ?_
  rw [add_comm δ]
  refine add_le_add ((w478103 _ _ _).trans ((w697349.w377017 _ _ _).trans ?_)) key
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hAC a ha, dist_self]) (by simp)]
  exact w697349.w041430 L hP hN (Nat.sub_le _ _) (w697349.w779989 hAU i)
    (w697349.w779989 (hF'.w205776 g) i) hτ

end w439130.E.w999802

end

end
