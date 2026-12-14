import P.M30886
import P.M97791
import P.M71251
import P.M48973
import P.M36589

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

private theorem w620680 (hL : v748001.w800262) (x : η → WittVector p S) (M : Submodule K S) {a : ℝ}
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
