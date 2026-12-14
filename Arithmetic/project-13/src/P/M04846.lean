import P.M30886
import P.M34219
import P.M11819
import P.M32066
import P.M82122
import P.M27795
import P.M04966

noncomputable section
namespace w439130.w078010
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217

namespace w932107

variable {p : ℕ} {K : Type} [Field K]

theorem w201548 [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (dep : ι → ℕ) (f : S →ₐ[K] S') (z : w300491 p ι S) (Q : v129527 K dep) :
    ev K dep (w300491.map f.toRingHom z) Q = f (ev K dep z Q) := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [w300491.map, WittVector.map_coeff]

theorem w480998 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : w300491 p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  unfold ev
  congr 1
  funext v
  exact h _ _ v.2

theorem w114621 [Fact p.Prime] {α S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z z' : w300491 p α S) (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.truncate n (w092630 p K z P) = WittVector.truncate n (w092630 p K z' P) := by
  unfold w092630
  rw [← RingHom.comp_apply, comp_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  funext l
  exact h l

theorem w656950 [Fact p.Prime] {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S']
    (f : S →ₐ[K] S') (z : w300491 p α S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map f.toRingHom (w092630 p K z P) = w092630 p K (w300491.map f.toRingHom z) P := by
  unfold w092630
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  have hf : (WittVector.map (p := p) f.toRingHom).comp (WittVector.map (algebraMap K S)) =
      WittVector.map (algebraMap K S') :=
    RingHom.ext fun w => WittVector.ext fun j => by simp [WittVector.map_coeff]
  rw [hf]
  rfl

theorem w695311 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : w300491 p ι S) (v : v973332 dep) :
    ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem w920867 [Fact p.Prime] {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z : w300491 p ι S) (l : ι) :
    WittVector.truncate n
        (w300491.map (ev K (fun _ : ι => n) z).toRingHom (w317477 p (fun _ : ι => n) K) l) =
      WittVector.truncate n (z l) := by
  ext j
  simp only [WittVector.coeff_truncate, w300491.map, WittVector.map_coeff, w317477, WittVector.coeff_mk, j.2,
    dite_true]
  exact w695311 _ z _

section Universal
variable (p K) [Fact p.Prime] (n : ℕ) {α β : Type}
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def w636893 : w007973 K n α := (w092630 p K (w317477 p (fun _ : α => n) K) den).coeff 0

abbrev w277551 : Type := Localization.Away (w636893 p K n den)

def w937253 : w300491 p α (w277551 p K n den) :=
  w300491.map (IsScalarTower.toAlgHom K (w007973 K n α) (w277551 p K n den)).toRingHom
    (w317477 p (fun _ : α => n) K)

theorem w651936 :
    (w092630 p K (w937253 p K n den) den).coeff 0 =
      algebraMap _ (w277551 p K n den) (w636893 p K n den) := by
  rw [w937253, ← w656950, WittVector.map_coeff]
  rfl

def w077511 [CharP (w277551 p K n den) p] : (WittVector p (w277551 p K n den))ˣ :=
  WittVector.mkUnit (a := (IsLocalization.Away.algebraMap_isUnit (w636893 p K n den)).unit)
    (A := w092630 p K (w937253 p K n den) den) (by
      rw [w651936, IsUnit.unit_spec])

def w819356 [CharP (w277551 p K n den) p] : w300491 p (α ⊕ β) (w277551 p K n den) :=
  Sum.elim (w937253 p K n den) fun l =>
    ↑(w077511 p K n den)⁻¹ * w092630 p K (w937253 p K n den) (num l)

theorem w948931 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : w300491 p α S) :
    ev K (fun _ : α => n) x (w636893 p K n den) = (w092630 p K x den).coeff 0 := by
  have h := congrArg (fun w => TruncatedWittVector.coeff ⟨0, hn⟩ w)
    (w114621 n _ x (w920867 (K := K) n x) den)
  simp only [WittVector.coeff_truncate] at h
  rw [← h, ← w656950, WittVector.map_coeff]
  rfl

def w102570 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : w300491 p α S)
    (h : IsUnit ((w092630 p K x den).coeff 0)) : w277551 p K n den →ₐ[K] S :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (w636893 p K n den))
    (f := ev K (fun _ : α => n) x) (by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, w948931 p K n den hn]
    exact h.pow k)

theorem w636467 (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : w300491 p α S)
    (h : IsUnit ((w092630 p K x den).coeff 0)) (r : w007973 K n α) :
    w102570 p K n den hn x h (algebraMap _ _ r) = ev K (fun _ : α => n) x r := by
  rw [w102570, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

theorem w549802 [CharP (w277551 p K n den) p] (hn : 0 < n) {S : Type} [CommRing S]
    [Algebra K S]
    (x : w300491 p (α ⊕ β) S) (h : IsUnit ((w092630 p K (x ∘ .inl) den).coeff 0))
    (w317217 : ∀ l, w092630 p K (x ∘ .inl) den * x (.inr l) = w092630 p K (x ∘ .inl) (num l))
    (A : w007973 K n (α ⊕ β)) :
    ev K _ x A = w102570 p K n den hn (x ∘ .inl) h (ev K _ (w819356 p K n den num) A) := by
  set ψ := w102570 p K n den hn (x ∘ .inl) h
  have w559697 : ∀ a, WittVector.truncate n (w300491.map ψ.toRingHom (w937253 p K n den) a) =
      WittVector.truncate n (x (.inl a)) := by
    intro a
    have e : w300491.map ψ.toRingHom (w937253 p K n den) a =
        w300491.map (ev K (fun _ : α => n) (x ∘ .inl)).toRingHom (w317477 p (fun _ : α => n) K) a := by
      refine WittVector.ext fun j => ?_
      simp only [w300491.map, w937253, WittVector.map_coeff]
      exact w636467 p K n den hn _ h _
    rw [e, w920867]
    rfl
  have hP : ∀ P, WittVector.truncate n
      (WittVector.map ψ.toRingHom (w092630 p K (w937253 p K n den) P)) =
      WittVector.truncate n (w092630 p K (x ∘ .inl) P) := fun P => by
    rw [w656950]
    exact w114621 n _ _ w559697 P
  have key : ∀ l, WittVector.truncate n (w300491.map ψ.toRingHom (w819356 p K n den num) l) =
      WittVector.truncate n (x l) := by
    rintro (a | l)
    · exact w559697 a
    · have hinv : WittVector.truncate n (WittVector.map ψ.toRingHom ↑(w077511 p K n den)⁻¹) *
          WittVector.truncate n (w092630 p K (x ∘ .inl) den) = 1 := by
        have hu1 : (↑(w077511 p K n den) : WittVector p (w277551 p K n den)) =
            w092630 p K (w937253 p K n den) den := WittVector.coe_mkUnit _
        rw [← hP, ← hu1, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
      have e : w300491.map ψ.toRingHom (w819356 p K n den num) (.inr l) =
          WittVector.map ψ.toRingHom ↑(w077511 p K n den)⁻¹ *
            WittVector.map ψ.toRingHom (w092630 p K (w937253 p K n den) (num l)) := map_mul _ _ _
      rw [e, map_mul, hP, ← w317217 l, map_mul, ← mul_assoc, hinv, one_mul]
  rw [← w201548, w480998 n x (w300491.map ψ.toRingHom (w819356 p K n den num))]
  intro l j hj
  have := congrArg (fun w => TruncatedWittVector.coeff ⟨j, hj⟩ w) (key l)
  simpa only [WittVector.coeff_truncate] using this.symm

end Universal

theorem w860281 : w570292 := by
  intro p _ K α β S _ _ _ _ n den num x A hn hinj h0 w317217 hA
  have hu : IsUnit ((w092630 p K (x ∘ .inl) den).coeff 0) := isUnit_iff_ne_zero.mpr h0
  have : Nontrivial (w277551 p K n den) :=
    (w102570 p K n den hn _ hu).toRingHom.domain_nontrivial
  have : CharP (w277551 p K n den) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  have w579418 : ev K _ (w819356 p K n den num) A = 0 := by
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj (Submonoid.powers (w636893 p K n den))
      (ev K _ (w819356 p K n den num) A)
    have h1 := congrArg (w102570 p K n den hn _ hu) hrm
    rw [map_mul, ← w549802 p K n den num hn x hu w317217 A, hA, zero_mul, w636467] at h1
    have hr : r = 0 := hinj (by rw [← h1, map_zero])
    rw [hr, map_zero] at hrm
    exact (IsLocalization.map_units _ m).mul_left_eq_zero.mp hrm
  intro S' _ _ x' w918091 w619238
  rw [w549802 p K n den num hn x' (isUnit_iff_ne_zero.mpr w918091) w619238 A, w579418, map_zero]

end w932107

open w932107 in
theorem w993071 : w932107 := fun _ => w860281

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w906888
open w357961.w080701 (w702044)

private theorem w906949 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β S : Type}
    [CommRing S] [Algebra K S] (hn : 0 < n) (den : MvPolynomial α (WittVector p K))
    (x : w300491 p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (w445050 p K n (β := β) den) =
      (w092630 p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [w445050, map_pow]
  congr 1
  have key : ∀ W : WittVector p (w007973 K n (α ⊕ β)), ev K (fun _ : α ⊕ β => n) x (W.coeff 0) =
      WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (w007973 K n (α ⊕ β)))) (fun a => w317477 p _ K (Sum.inl a))
        den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp only [ev, AlgHom.toRingHom_eq_coe, w317477, Function.comp_apply,
      WittVector.constantCoeff_apply, WittVector.map_coeff, WittVector.coeff_mk, hn, ↓reduceDIte,
      RingHom.coe_coe]
    exact aeval_X _ _

theorem w894406 : w044297 := by
  intro w564485 w953084 w630204 N n k H len t c hn hc k' hk' p _ α β κ _ _ _ den num ρ u τ γ hden
    hnum hρ hτ w487204 x hx w225853
  by_cases h0 : w445050 p (w702044 p) n (β := β) den = 0
  · have h := congrArg (ev (w702044 p) (fun _ : α ⊕ β => n) fun l => x (.inl l)) h0
    rw [w906949 hn, map_zero] at h
    have hw : w092630 p (w702044 p) ((fun l => x (.inl l)) ∘ Sum.inl) den =
        eval (fun l => x (.inl (.inl l))) den := by
      simp only [w092630, coe_eval₂Hom, eval]
      congr 1
    rw [hw] at h
    exact pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h
  obtain ⟨T, w275348, w313712, w795580, w307406⟩ :=
    (w564485 p (w702044 p) n).1 α β den num N 1 hn one_pos hden hnum h0
  let D : w044297.v999155 p α β κ :=
    { n := n, N := N, k := k, H := H, len := len, t := t, c := c, k' := k', den := den,
      num := num, ρ := ρ, u := u, τ := τ, γ := γ, w054410 := hn, w698356 := hc, w724485 := hk',
      w827875 := hden, num_le := hnum, w462804 := hρ, w270539 := hτ, w313984 := h0, T := T,
      w194135 := w275348, T_one := by rw [w313712, mul_one],
      w073507 := fun ω t₀ δ A ht₀ hω hA => by simpa only [mul_one] using w795580 ω t₀ δ A ht₀ hω hA,
      w830762 := fun b A hb hA hV => by simpa [w717044, w783971] using w307406 b A hb hA hV,
      w572395 := (w564485 p (w702044 p) n).2.2.2.1, w953084 := w953084, w630204 := w630204 }
  obtain ⟨𝒞, h𝒞⟩ := D.w452702 w487204
  have w062250 : ∀ a ≤ D.len, D.w576900 𝒞 a := by
    intro a
    induction a with
    | zero => exact fun _ => D.w115460 𝒞 h𝒞
    | succ a ih => exact fun ha => D.w729975 𝒞 h𝒞 ha (ih (Nat.le_of_succ_le ha))
  exact D.w598938 𝒞 h𝒞 (w062250 _ le_rfl) x hx w225853

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V w439130.w966260.v542217
open w439130.V.v801307 (specialize w807485 v810589 v834387)
open w439130.V.w618655 (v992012)
open w357961.w080701 (w702044)
open Fintype (card)
open w439130.w906888

namespace w649736

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]
  {n : ℕ}

private theorem w543882 (hL : v748001.w800262) (x : η → WittVector p S) (a b : ℝ) :
    v748001.w714333 p K n x a * v748001.w714333 p K n x b ≤ v748001.w714333 p K n x (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hL p K n η S x).2.2.1 a b _ _ hy hz

private theorem w620680 (hL : v748001.w800262) (x : η → WittVector p S)
    (M : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : M ≤ M * v748001.w714333 p K n x a := fun m hm => by
  simpa using Submodule.mul_mem_mul hm ((hL p K n η S x).1 ha (hL p K n η S x).2.1)

omit [CharP K p] in
private theorem w419799 {κ : Type} (r : κ → WittVector p S) {k k' : ℕ} (h : k ≤ k') :
    w712334 p K n k r ≤ w712334 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ fun _ hQ =>
    w606670.2 fun a ha => (w606670.1 hQ a ha).trans (by exact_mod_cast h))

private theorem v912143 {g k : ℕ} (hk : k ≤ g) :
    (g + 2) ^ 8 * k + (g + 2) ^ 8 * k + (g + 2) ^ 12 ≤ (g + 2) ^ 20 := by
  have h1 : (g + 2) ^ 8 * k ≤ (g + 2) ^ 12 :=
    calc (g + 2) ^ 8 * k ≤ (g + 2) ^ 8 * (g + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (g + 2) ^ 9 := (pow_succ _ _).symm
      _ ≤ (g + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 20 :=
    calc 3 * (g + 2) ^ 12 ≤ (g + 2) ^ 8 * (g + 2) ^ 12 :=
          Nat.mul_le_mul_right _
            (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 8))
      _ = (g + 2) ^ 20 := by rw [← pow_add]
  linarith

end w649736

open w649736 in
theorem w782421 : w649736 := by
  intro hL w773021 γ ι ζ φ μ κ _ _ _ _ _ _ 𝒜 n k len g w002935 den cof num ρ' hn hP hg hsize hb w694965 p _
    c' c hc hchain τ s s' hτ k' hk' S _ _ x E hE hnum 𝒪 𝓡
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (w702044 p) S).injective p
  obtain ⟨t, w873567, u, hX, w193190, hu, ht, w263129, hus, hDs, w761064, -, w004160⟩ :=
    w151050 hL 𝒜 n k g den cof num hn hP hg hsize hb p c' c hc S (x ∘ .inl) E hE
  obtain ⟨𝒞, h0, w424931, hlast⟩ := hchain S t w873567 w193190
  let y : Option (Option ι ⊕ μ × (φ × Fin 4 ⊕ Fin 2)) → WittVector p S :=
    fun o => o.elim E (x ∘ .inl)
  let cS : γ → WittVector p S := fun a => WittVector.map (algebraMap (w702044 p) S) (c a)
  let J := v748001.w714333 p (w702044 p) n y
  let w577626 := v748001.w714333 p (w702044 p) n (fun o : Option ι => o.elim w873567 t) k
  let w077610 := w712334 p (w702044 p) n k fun i => w021680 cS t (𝒜.ρ i)
  obtain ⟨hmono, -, -, -, -, -, -, hsub⟩ := hL p (w702044 p) n _ S y
  have w105152 : k ≤ g := by omega
  have w290856 : (g + 2) ^ 20 ≤ k' := hk'
  have hsum := v912143 w105152
  have hA : (g + 2) ^ 8 * k + (g + 2) ^ 8 * k ≤ k' :=
    (Nat.le_add_right _ _).trans (hsum.trans w290856)
  have w535767 : g ≤ k' := (Nat.le_add_right g 2).trans ((Nat.le_self_pow (by norm_num) _).trans w290856)
  have hO : w577626 ≤ J (((g + 2) ^ 8 * k : ℕ) : ℝ) := by
    have := hsub (Option ι) (fun o => o.elim w873567 t) ((g + 2) ^ 8) k fun o => by
      cases o; exacts [w263129, ht _]
    simpa using this
  have hρ : ∀ i, w021680 cS t (𝒜.ρ i) = w092630 p (w702044 p) (x ∘ .inl) (specialize c' (ρ' i)) * u := by
    intro i
    rw [v801307.w914032.w830735, w694965 (WittVector p S)
      (fun a => WittVector.map (algebraMap (w702044 p) S) (c' a)) (x ∘ .inl) cS t
      (fun a => by rw [hc a, map_mul]) hX i]
    linear_combination (-w021680 cS t (𝒜.ρ i)) * hu
  have hR : w077610 ≤ 𝓡 * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
    (congrArg (fun r => w712334 p (w702044 p) n k r) (funext hρ)).le.trans
      ((w029640 hL _ _ u hus k).trans (mul_le_mul' (w419799 _ (w105152.trans w535767)) le_rfl))
  have hc0 : (0 : ℝ) ≤ (((g + 2) ^ 8 * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : ∀ C : Submodule (w702044 p) S, (C ⊔ w077610) * w577626 ≤
      (C ⊔ 𝓡) * J ((((g + 2) ^ 8 * k : ℕ) : ℝ) + (((g + 2) ^ 8 * k : ℕ) : ℝ)) := fun C =>
    calc (C ⊔ w077610) * w577626
        ≤ (C ⊔ 𝓡) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) * J (((g + 2) ^ 8 * k : ℕ) : ℝ) :=
          mul_le_mul' (sup_le ((w620680 hL _ C hc0).trans (mul_le_mul' le_sup_left le_rfl))
            (hR.trans (mul_le_mul' le_sup_right le_rfl))) hO
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl (w543882 hL _ _ _)
  have w405475 : ∀ C : Submodule (w702044 p) S,
      (C ⊔ w077610) * w577626 * J (((g + 2) ^ 12 : ℕ) : ℝ) ≤ (C ⊔ 𝓡) * 𝒪 := by
    intro C
    refine (mul_le_mul' (key C) le_rfl).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ((w543882 hL _ _ _).trans (hmono ?_))
    exact_mod_cast hsum.trans w290856
  refine ⟨𝒞, h0, fun a ha => ⟨(w424931 a ha).1.trans (hO.trans (hmono ?_)), fun q hq => ?_⟩, ?_⟩
  · exact_mod_cast (Nat.le_add_right _ _).trans hA
  · obtain ⟨P, R, w261715, w248363, w937202, w681560, hPR⟩ := w377775 w773021 𝒜 n k g den cof num hn hP hg
      hb p c' c hc τ s s' hτ k' w290856 S x E hE hnum t w873567 hX w193190 hDs w004160 (w002935 a) q
      ((𝒞 a ⊔ w077610) * w577626) fun f => (w424931 a ha).2 f hq
    exact ⟨P, R, w261715, w248363, w937202, sup_le_sup_left (w405475 _) _ w681560, w405475 _ hPR⟩
  · refine ((key _).trans (mul_le_mul' le_rfl (hmono ?_))) hlast
    exact_mod_cast hA

end w439130.w078010

end
