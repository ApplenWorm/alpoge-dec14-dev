import P.M74285
import P.M30314

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

namespace w967288

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n : ℕ}

def v812463 {N : ℕ} (E : w131897 → Fin (n + 1) → ZMod N) (T : Finset (Fin (n + 1))) : w131897 → T → ZMod N :=
  fun ω b => E ω b

theorem w133732 {N : ℕ} [NeZero N] {Δ : Type} {E : w131897 → Fin (n + 1) → ZMod N} {Z : w131897 → Δ} (hE : w369767 E)
    (w478534 : Indep E Z) {T : Finset (Fin (n + 1))} {b : Fin (n + 1)} (hb : b ∉ T) :
    Indep (fun ω => E ω b) (v908891 (v812463 E T) Z) :=
  w426155 (w369767.w589678 (E := fun α ω => E ω α) hE (i := fun t : T => t.1) fun t h => hb (h ▸ t.2))
    (w478534.mono (fun _ _ e => congrArg (fun f : Fin (n + 1) → ZMod N => (f b, fun t : T => f t)) e) fun _ _ e => e)

theorem w009163 {N : ℕ} [NeZero N] {E : w131897 → Fin (n + 1) → ZMod N} (hE : w369767 E) (i : Fin n) (v : ℤ) :
    w369767 (w927146 E i v) := by
  let f : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e e' => by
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

theorem w951780 (L : w057328 D η l) (w484628 : w080701.w478944 p η l) {j : ℕ} (hj : j ≤ n) {E : w131897 → ZMod (p ^ n)}
    (hE : w369767 E) : w521195 (w170394 η l • (L.G j).up n E) ∧ v050344 E (w170394 η l • (L.G j).up n E) :=
  have h := ((L.good j).w649889 w484628 hj).1
  ⟨(h.w252960 E hE).smul _, w979112 (h.eqv.v062926 hE) _⟩

theorem w880023 (w714486 : w922211) (w544361 : w092033) (L : w057328 D η l) {k : ℕ} {c : Fin k → ℤ}
    {E : w131897 → Fin (n + 1) → ZMod (p ^ n)} {Δ : Type} {Z : w131897 → Δ} {y : Fin k → W.M.F} (J : Fin n → W.M.F)
    (w513829 : ∀ a, J a = w170394 η l • (L.G (n - a)).up n fun ω => E ω a.castSucc) (w484628 : w080701.w478944 p η l)
    (hc : Function.Injective fun a => (c a : ZMod p)) (hE : w369767 E) (w478534 : Indep E Z) (hy : ∀ v, v050344 Z (y v))
    (T : Finset (Fin n)) : w512847 p c (fun v => w381257 T J ⊞₂ y v) 0 = (k : ℝ≥0) • w381257 T J ⊞₂ w512847 p c y 0 := by
  have hunif : ∀ b : Fin (n + 1), w369767 fun ω => E ω b := fun b => w369767.v122109 (E := fun α ω => E ω α) hE b
  have w812727 : ∀ a, w521195 (J a) ∧ v050344 (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [w513829]; exact w951780 L w484628 (Nat.sub_le n a) (hunif _)
  have hind : w380137 fun a (ω : w131897) => E ω (Fin.castSucc a) :=
    (w834876.1 (w369767.v182645 (E := fun α ω => E ω α) hE (Fin.castSucc_injective n))).2
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by rw [map_intCast, map_intCast]; exact h))
  induction T using Finset.induction_on with
  | empty => simp [w381257]
  | insert a T ha ih =>
    have hi : Indep (fun ω => E ω a.castSucc) (v908891 (v812463 E (T.image Fin.castSucc)) Z) :=
      w133732 hE w478534 (by simpa [Fin.castSucc_inj] using ha)
    have hT : v050344 (v908891 (v812463 E (T.image Fin.castSucc)) Z) (w381257 T J) := (w140289 _).1.w381257 fun b hb =>
      (w812727 b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1 ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
    have hy' : ∀ v, v050344 (v908891 (v812463 E (T.image Fin.castSucc)) Z) (y v) := fun v =>
      (hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2
    have hH : v050344 (v908891 (v812463 E (T.image Fin.castSucc)) Z) (w512847 p c y 0) := w118409 hc' hy' 0
    rw [w714486 hind (fun b => w812727 b) (Finset.mem_insert_self a T), Finset.erase_insert ha]
    simp only [fun v => (w408906 hi (w812727 a).1 (w812727 a).2 hT (hy' v)).2.symm]
    rw [w513829 a, w544361 L w484628 (Nat.sub_le n a) hc (hunif _) hi (fun v => w005887 hT (hy' v)) _ 0, ih, w658576,
      mul_smul, ← w513829 a]
    exact (w408906 hi ((w812727 a).1.smul k) (w979112 (w812727 a).2 k) (w979112 hT k) hH).2

end w967288

open w967288 in
theorem w047168 (w714486 : w922211) (w544361 : w092033) (w551480 : w127799) : w967288 := by
  intro p _ _ W _ n k l t η Δ D L c E Z y i w484628 ht hη hk hlk hc hE w478534 hy
  have hunif : ∀ b : Fin (n + 1), w369767 fun ω => E ω b := fun b => w369767.v122109 (E := fun α ω => E ω α) hE b
  have w660186 := i.isLt
  obtain ⟨O, hO⟩ : ∃ O : Finset (Fin n), ∀ a, a ∈ O ↔ a ≠ i ∧ (a : ℕ) ≠ i + 1 :=
    ⟨Finset.univ.filter fun a => a ≠ i ∧ (a : ℕ) ≠ i + 1, fun a => by simp⟩
  have hsucc : i.succ ∉ O.image Fin.castSucc := by
    simp only [Finset.mem_image, hO, not_exists, not_and]
    intro a ha e
    exact ha.2 (by simpa [Fin.ext_iff] using e)
  have hcast : i.castSucc ∉ insert i.succ (O.image Fin.castSucc) := by
    simp only [Finset.mem_insert, Finset.mem_image, hO, not_or, not_exists, not_and]
    exact ⟨(Fin.castSucc_lt_succ : i.castSucc < i.succ).ne, fun a ha e => ha.1 (Fin.castSucc_injective n e)⟩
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
  obtain ⟨J, w513829⟩ : ∃ J : Fin n → W.M.F, ∀ a, J a = w170394 η l • (L.G (n - a)).up n fun ω => E ω a.castSucc :=
    ⟨_, fun _ => rfl⟩
  have w812727 : ∀ a, w521195 (J a) ∧ v050344 (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [w513829]; exact w951780 L w484628 (Nat.sub_le n a) (hunif _)
  have w588089 : v050344 (v908891 (v812463 E (O.image Fin.castSucc)) Z) (w381257 O J) := (w140289 _).1.w381257 fun b hb =>
    (w812727 b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1 ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
  have hln : ∀ v : ℤ, (fun ω => w927146 E i v ω i) = v642264 (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v :=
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
    obtain ⟨w990159, w353089⟩ : ∃ w990159 : Fin n → W.M.F, w990159 = fun a : Fin n => w170394 η l • (L.G (n - a)).up n fun ω => w927146 E i v ω a :=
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
  have w036682 : ∀ (v : ℤ) (w : W.M.F), v050344 Z w → w078492 L n (w927146 E i v) ⊞₂ w = x v ⊞₂ (w381257 O J ⊞₂ w) :=
    fun v w hw => by
      rw [(hsplit v).2]
      exact (w408906 hind (hsplit v).1 (w941451 v) w588089 (hw.mono fun _ _ e => (Prod.ext_iff.1 e).2)).2.symm
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by rw [map_intCast, map_intCast]; exact h))
  have hH : v050344 Z (w512847 p c y 0) := w118409 hc' hy 0
  have w687878 : ∀ v, v050344 (v908891 (v812463 E (O.image Fin.castSucc)) Z) (w381257 O J ⊞₂ y v) := fun v =>
    w005887 w588089 ((hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2)
  have w286148 := w551480 L w484628 (by omega) hk hc w974735 hind w687878 hx 0
  have w532320 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [show (fun v => w078492 L n (w927146 E i (c v)) ⊞₂ y v) = fun v => x (c v) ⊞₂ (w381257 O J ⊞₂ y v) from
      funext fun v => w036682 _ _ (hy v), w286148.1, w880023 w714486 w544361 L J w513829 w484628 hc hE w478534 hy O,
    w036682 0 _ (w979112 hH _), w658576, w658576, smul_smul, inv_mul_cancel₀ w532320, one_smul]
  refine (w933315 _ _ _ _).trans ?_
  rw [dist_self, add_zero,
    show x 0 = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • x 0 by rw [smul_smul, inv_mul_cancel₀ w532320, one_smul], w889043,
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
