import P.M96061
import P.M12290
import P.M59626
import P.M72376

noncomputable section

open MvPolynomial w439130.V w439130.V.w052580 NumberField Module

namespace w439130.w733592.w726078

inductive v692232 (K L : Type) (n M c s : ℕ) where
  | unit (u : Fin n → L)
  | small (u : Fin n → L) (x : K)
  | eqn (u : Fin n → L) (x : K) (j : Fin c) (b : Fin (M + 1)) (l : Fin s)
  | integer (n : ℕ)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : v827334 k K} (Δ : w546665 Y) (P : w351061.Pair)
  (ι : P.K →+* K) (m : ℕ) {p : ℕ} (f : Fin (p + 1) → K)

abbrev w838412 : Type := v692232 K P.K P.n Y.M Δ.count Δ.size

def w927846 (j : Fin Δ.count) (l : Fin Δ.size) : K := aeval Y.x (Δ.eqn j l)

def v687809 (u : Fin P.n → P.K) (y : K) (i : Fin (p + 1)) : K := (f i / ι (P.w965591 u) ^ m) ^ Δ.level / y ^ m

def v761929 : w838412 Δ P → Option (Fin P.n → P.K)
  | .unit u => some u
  | .small u _ => some u
  | .eqn u _ _ _ _ => some u
  | .integer _ => none

def v225906 : w838412 Δ P → Prop
  | .unit u => P.w965591 u ≠ 0
  | .small u x => P.w965591 u ≠ 0 ∧ x ≠ 0
  | .eqn u x j _ l => P.w965591 u ≠ 0 ∧ x ≠ 0 ∧ w927846 Δ j l ≠ 0
  | .integer _ => True

open Classical in
def w442108 : w838412 Δ P → Finset K
  | .unit u => Finset.univ.image (v687809 Δ P ι m f u 1) ∪ Finset.univ.image (fun i => ι (u i)) ∪
      Finset.univ.image (fun i => (ι (u i))⁻¹)
  | .small u x => Finset.univ.image (v687809 Δ P ι m f u (x ^ Δ.level))
  | .eqn u x j b l => Finset.univ.image (v687809 Δ P ι m f u (x ^ Δ.weight j)) ∪
      Finset.univ.image (fun i => Y.x i / Y.x b) ∪
      {x * Y.x b ^ Δ.deg j / w927846 Δ j l, w927846 Δ j l / (x * Y.x b ^ Δ.deg j)} ∪
      Finset.univ.image (fun l' => w927846 Δ j l' / w927846 Δ j l)
  | .integer _ => ∅

open Classical in
def w106818 : w838412 Δ P → Finset K
  | .unit _ => ∅
  | .small _ x => {x}
  | .eqn _ x _ _ _ => {x}
  | .integer n => {((n + 2 : ℕ) : K)}

open Classical in
def w489452 (c : w838412 Δ P) : Finset K := if v225906 Δ P c then w442108 Δ P ι m f c else ∅

open Classical in
def w637107 (c : w838412 Δ P) : Finset K := if v225906 Δ P c then w106818 Δ P c else {1}

theorem w238471 {c : w838412 Δ P} {u : Fin P.n → P.K} (hc : v225906 Δ P c)
    (hu : v761929 Δ P c = some u) : P.w965591 u ≠ 0 := by
  cases c <;> simp only [v761929, Option.some.injEq, reduceCtorEq] at hu <;> subst hu <;>
    simp only [v225906] at hc <;> first | exact hc | exact hc.1

theorem w729022 {c : w838412 Δ P} (hc : v761929 Δ P c = none) : ∃ n, c = .integer n := by
  cases c <;> simp only [v761929, reduceCtorEq] at hc
  exact ⟨_, rfl⟩

private theorem v776837 {O : ValuationSubring K} {a : K} {e : ℕ} (he : 0 < e) (h : a ^ e ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff he.ne').mp h

private theorem w271188 {O : ValuationSubring K} {a y : K} {e m : ℕ} (he : 0 < e) (hy : y ∈ O)
    (hy0 : y ≠ 0) (h : a ^ e / y ^ m ∈ O) : a ∈ O := by
  refine v776837 he ?_
  rw [← div_mul_cancel₀ (a ^ e) (pow_ne_zero m hy0)]
  exact mul_mem h (pow_mem hy m)

theorem w819307 {O : ValuationSubring K} {c : w838412 Δ P} {u : Fin P.n → P.K} (hc : v225906 Δ P c)
    (hu : v761929 Δ P c = some u) (hA : ∀ a ∈ w489452 Δ P ι m f c, a ∈ O)
    (hB : ∀ b ∈ w637107 Δ P c, O.valuation b < 1) (i : Fin (p + 1)) : f i / ι (P.w965591 u) ^ m ∈ O := by
  have hA' : ∀ a ∈ w442108 Δ P ι m f c, a ∈ O := by simpa only [w489452, hc, ↓reduceIte] using hA
  have hB' : ∀ b ∈ w106818 Δ P c, O.valuation b < 1 := by simpa only [w637107, hc, ↓reduceIte] using hB
  cases c with
  | unit u' =>
    simp only [v761929, Option.some.injEq] at hu
    subst hu
    have hq := hA' (v687809 Δ P ι m f u' 1 i) (by simp [w442108])
    exact w271188 Δ.w124439 (one_mem O) one_ne_zero hq
  | small u' x =>
    simp only [v761929, Option.some.injEq] at hu
    subst hu
    have hx0 : x ≠ 0 := hc.2
    have hx : x ∈ O := (O.valuation_le_one_iff x).mp (hB' x (by simp [w106818])).le
    have hq := hA' (v687809 Δ P ι m f u' (x ^ Δ.level) i) (by simp [w442108])
    exact w271188 Δ.w124439 (pow_mem hx _) (pow_ne_zero _ hx0) hq
  | eqn u' x j b l =>
    simp only [v761929, Option.some.injEq] at hu
    subst hu
    have hx0 : x ≠ 0 := hc.2.1
    have hx : x ∈ O := (O.valuation_le_one_iff x).mp (hB' x (by simp [w106818])).le
    have hq := hA' (v687809 Δ P ι m f u' (x ^ Δ.weight j) i) (by simp [w442108])
    exact w271188 Δ.w124439 (pow_mem hx _) (pow_ne_zero _ hx0) hq
  | integer n => simp [v761929] at hu

theorem w626513 [NumberField k] (w885552 : w848776) {τ : Fin p → K} (w423081 : Δ.w778047 m τ f)
    {h : P.n = p} {τ₀ : Fin P.n → P.K} {f₀ : Fin (p + 1) → P.K} (hbase : v696127 (k := k) τ f P ι h τ₀ f₀)
    (O : ValuationSubring K) : ∃ c : w838412 Δ P, v225906 Δ P c ∧ (∀ a ∈ w489452 Δ P ι m f c, a ∈ O) ∧
      ∀ b ∈ w637107 Δ P c, O.valuation b < 1 := by
  classical
  rcases w278199 (k := k) O with ⟨n, hn⟩ | hk
  · refine ⟨.integer n, trivial, ?_, ?_⟩
    · simp [w489452, v225906, w442108]
    · simpa [w637107, v225906, w106818] using hn
  obtain ⟨u, y, w513829, hy0, hq, w869464⟩ := w885552 k K Y Δ p m τ f P ι h τ₀ f₀ w423081 hbase O hk
  rcases w869464 with ⟨hu, rfl⟩ | ⟨x, hx, rfl | ⟨j, ⟨b, l, hb, w573381, hmax⟩, rfl⟩⟩
  · have hV : v225906 Δ P (.unit u) := w513829
    refine ⟨.unit u, hV, ?_, ?_⟩
    · simp only [w489452, hV, ↓reduceIte, w442108, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact hq i
      · exact (O.valuation_le_one_iff _).mp (hu i).le
      · exact (O.valuation_le_one_iff _).mp (by rw [map_inv₀, hu i, inv_one])
    · simp [w637107, hV, w106818]
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow Δ.w124439.ne')
    have hV : v225906 Δ P (.small u x) := ⟨w513829, hx0⟩
    refine ⟨.small u x, hV, ?_, ?_⟩
    · simp only [w489452, hV, ↓reduceIte, w442108, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ⟨i, rfl⟩
      exact hq i
    · simpa [w637107, hV, w106818] using hx
  · have hxb : Y.x b ^ Δ.deg j ≠ 0 := pow_ne_zero _ (Y.x_ne b)
    have hv' : O.valuation x = O.valuation (w927846 Δ j l / Y.x b ^ Δ.deg j) := w573381
    have hE : w927846 Δ j l ≠ 0 := by
      intro hE
      obtain ⟨l', hl'⟩ := Δ.proper j
      have h0 := hmax l'
      rw [show aeval Y.x (Δ.eqn j l) = 0 from hE, map_zero, le_zero_iff, Valuation.zero_iff] at h0
      exact hl' h0
    have w357609 : O.valuation (w927846 Δ j l / Y.x b ^ Δ.deg j) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (div_ne_zero hE hxb)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hv'
      exact w357609 hv'.symm
    have hV : v225906 Δ P (.eqn u x j b l) := ⟨w513829, hx0, hE⟩
    have hunit : O.valuation (x * Y.x b ^ Δ.deg j / w927846 Δ j l) = 1 := by
      rw [show x * Y.x b ^ Δ.deg j / w927846 Δ j l = x / (w927846 Δ j l / Y.x b ^ Δ.deg j) by
        field_simp, map_div₀, hv', div_self w357609]
    refine ⟨.eqn u x j b l, hV, ?_, ?_⟩
    · simp only [w489452, hV, ↓reduceIte, w442108, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      rintro a (((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl | rfl) | ⟨l', rfl⟩)
      · exact hq i
      · exact hb i
      · exact (O.valuation_le_one_iff _).mp hunit.le
      · refine (O.valuation_le_one_iff _).mp ?_
        rw [← inv_div, map_inv₀, hunit, inv_one]
      · refine (O.valuation_le_one_iff _).mp ?_
        rw [map_div₀]
        exact div_le_one_of_le₀ (hmax l') zero_le
    · simpa [w637107, hV, w106818] using hx

end w439130.w733592.w726078
