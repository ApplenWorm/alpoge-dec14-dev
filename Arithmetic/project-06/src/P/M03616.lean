module
public import P.M45383
import P.M48751
import P.M38764

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Matrix w439130.V.w618655 w439130.V.w121505.w993777
open Fintype (card)

theorem w059209 : w976543 := by
  intro w686387 w842139 w064394 w149453 w241891 hIB w755951 F _ _ 𝒢 a a' X L r N ι γ β _ _ _ ξ y I v u τ w181343 f hτ
    hfU hfind w577065 w C A B
  classical
  obtain ⟨hb2, hsa, w262821, w272338, hbasis, -, -, -, -, w083319, -, -⟩ := w181343
  have w861954 : 𝒢.s ≤ a' := w262821.1
  have w437825 : a' ≤ L := w262821.2.1
  have hX : 2 ≤ X := w262821.2.2.1
  have hX1 : 1 ≤ X := by omega
  have w916769 : 0 < a' := w001177 hb2
  have w853262 : w314825 r a ≤ a' := w393663 hb2
  have w239411 : a ≤ w314825 r a := w595092 r a
  have hcard := hbasis.2
  simp only [Fintype.card_fin] at hcard
  have w033726 : r ≤ a' := by omega
  have w347962 : card β ≤ a' := by omega
  have w820045 : card ι ≤ a' := by have := w272338.1; omega
  have w498977 : 𝒢.v810589 X L v :=
    ⟨hbasis.1.1.comp Sum.inl Sum.inl_injective, fun b i => hbasis.1.2 (Sum.inl b) i⟩
  have huF : 𝒢.v810589 X L u :=
    ⟨hbasis.1.1.comp Sum.inr Sum.inr_injective, fun b i => hbasis.1.2 (Sum.inr b) i⟩
  have w482615 := w626004 a' L r w033726
  obtain ⟨c1, hc1⟩ : ∃ c, c = w353121 a' 1 := ⟨_, rfl⟩
  obtain ⟨c2, w009678⟩ : ∃ c, c = w353121 a' 2 := ⟨_, rfl⟩
  obtain ⟨w915672, hc3⟩ : ∃ c, c = w353121 a' 3 := ⟨_, rfl⟩
  obtain ⟨w905775, w148024⟩ : ∃ c, c = w353121 a' 4 := ⟨_, rfl⟩
  obtain ⟨w550517, w833170⟩ : ∃ c, c = w353121 a' 6 := ⟨_, rfl⟩
  obtain ⟨w588463, hR1⟩ : ∃ R, R = (r + 1) * w353121 a' 1 := ⟨_, rfl⟩
  have w540849 : (r + 6) * w353121 a' 1 = w588463 + 5 * c1 := by rw [hR1, hc1]; ring
  rw [w540849] at w482615
  have h21 : c1 ≤ c2 := by rw [hc1, w009678]; exact w220571 a' (by norm_num)
  have h32 : c2 ≤ w915672 := by rw [w009678, hc3]; exact w220571 a' (by norm_num)
  have w954857 : w915672 ≤ w905775 := by rw [hc3, w148024]; exact w220571 a' (by norm_num)
  have w235455 : 1 ≤ c1 := by rw [hc1]; exact w216371 a' 1
  rw [← hc1, ← w009678, ← hc3, ← w148024, ← w833170] at w482615
  obtain ⟨w763331, w262360⟩ : ∃ L', L' = L + c1 + w915672 := ⟨_, rfl⟩
  obtain ⟨L1, w831488⟩ : ∃ L', L' = w763331 + c2 := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L', L' = L1 + c1 := ⟨_, rfl⟩
  obtain ⟨w556393, w643367⟩ : ∃ L', L' = L2 + c1 := ⟨_, rfl⟩
  obtain ⟨w024037, w998525⟩ : ∃ L', L' = L + c1 + w915672 + c2 + (w588463 + 5 * c1) := ⟨_, rfl⟩
  have w528665 : ∀ L' k, L ≤ L' → L' + w353121 a' k ≤ L + w550517 → 𝒢.w131981 a' X L' k := fun L' k h1 h2 =>
    ⟨w861954, w437825.trans h1, hX, fun H hH hs => w262821.2.2.2 H hH
      (w920146 hX1 le_rfl (w666759 (w833170 ▸ h2)) hs)⟩
  have w546358 : ∀ {L' L'' : ℕ} {g : 𝒢.K}, L' ≤ L'' → 𝒢.w799124 X L' g → 𝒢.w799124 X L'' g :=
    fun h hg => 𝒢.w781718 hX1 le_rfl h hg
  have hD : ∀ (L' : ℕ) (d : Derivation ℚ 𝒢.K 𝒢.K) (g : 𝒢.K), L ≤ L' → L' + c2 ≤ L + w550517 →
      𝒢.w799124 X L' g → (∀ i, 𝒢.w799124 X L' (d (𝒢.T i))) → 𝒢.w799124 X (L' + c2) (d g) :=
    fun L' d g h1 h2 hg hd =>
      w009678 ▸ (w064394 F 𝒢 a' X L').2.2.2.2.2.1 g d (w528665 L' 2 h1 (w009678 ▸ h2)) hg hd
  have hInv : ∀ (L' : ℕ) (g : 𝒢.K), L ≤ L' → L' + 1 ≤ L + w550517 → 𝒢.w799124 X L' g →
      𝒢.w799124 X (L' + 1) g⁻¹ :=
    fun L' g h1 h2 hg => ((w064394 F 𝒢 a' X L').2.2.2.2.1 g (w528665 L' 0 h1 (by simpa [w353121] using h2))
      hg).2
  have hMul : ∀ (L' : ℕ) {g g' : 𝒢.K}, a' ≤ L' → 𝒢.w799124 X L' g → 𝒢.w799124 X L' g' →
      𝒢.w799124 X (L' + c1) (g * g') :=
    fun L' _ _ h hg hg' => hc1 ▸ w919850 𝒢 (w064394 F 𝒢 a' X L').2.2.2.1 w861954 w916769 h hX hg hg'
  have hSub : ∀ (L' : ℕ) {g g' : 𝒢.K}, a' ≤ L' → 𝒢.w799124 X L' g → 𝒢.w799124 X L' g' →
      𝒢.w799124 X (L' + c1) (g - g') :=
    fun L' _ _ h hg hg' => hc1 ▸ w708941 𝒢 (w064394 F 𝒢 a' X L').2.2.2.1 w861954 w916769 h hX hg hg'
  have hfA : ∀ m, f m ∈ 𝒢.z.A ∧ 𝒢.z.val (f m) ≠ 0 := fun m => ⟨(hfU.2 m).1.1, (hfU.2 m).2⟩
  have w892859 : ∀ l, ξ l ∈ 𝒢.z.A ∧ 𝒢.z.val (ξ l) ≠ 0 := fun l => ⟨(w272338.2 l).1.1, (w272338.2 l).2⟩
  have w218222 : ∀ l, ξ l ≠ 0 := fun l h => (w892859 l).2 (by rw [h]; exact v767216 _)
  have hfR : ∀ m, 𝒢.w799124 X w763331 (f m) := fun m => w546358 (by omega) ((hfU.2 m).1)
  have w448493 : ∀ l, 𝒢.w799124 X w763331 (ξ l) := fun l => w546358 (by omega) (w272338.2 l).1
  have w533868 : ∀ b m, 𝒢.w799124 X L1 (u b (f m)) := fun b m =>
    w831488 ▸ hD w763331 _ _ (by omega) (by omega) (hfR m) fun i => w546358 (by omega) (huF.2 b i)
  have w338518 : ∀ i l, 𝒢.w799124 X L1 (v i (ξ l)) := fun i l =>
    w831488 ▸ hD w763331 _ _ (by omega) (by omega) (w448493 l) fun k => w546358 (by omega) (w498977.2 i k)
  obtain ⟨If, hIf, w462285⟩ := w842139 F (Fin N) β w (𝒢.z.val ∘ f) (𝒢.w581994 u f) (fun m => (hfA m).2)
    hfind
  have w979107 := w570478 𝒢 w149453 (w528665 L1 2 (by omega) (by rw [← w009678]; omega))
    w820045 v ξ I w338518 w083319
  obtain ⟨w570836, w332501, w732358⟩ := w842139 F ι (Fin r) w (𝒢.z.val ∘ ξ) (𝒢.w581994 v ξ) (fun l => (w892859 l).2)
    w979107
  have w410702 := w639306 𝒢 u f If hfA (fun b m => (w533868 b m).1) hIf
  have w329916 := w639306 𝒢 v ξ w570836 w892859 (fun i l => (w338518 i l).1) w332501
  obtain ⟨w205455, w577635⟩ := w241891 F 𝒢 a' X (L + w353121 a' 1) β (f ∘ If) u
    (w528665 _ 3 (by omega) (by rw [← hc1, ← hc3]; omega)) ⟨w347962, fun b => hfU.2 (If b)⟩
    (𝒢.w698232 hX1 le_rfl (by omega) huF) w410702
  obtain ⟨w855222, w823071, -, w959069, -, -⟩ := w577635
  obtain ⟨w996845, w403388⟩ := w241891 F 𝒢 a' X L (Fin r) (ξ ∘ w570836) v (w528665 L 3 le_rfl (by rw [← hc3]; omega))
    ⟨by simpa using w033726, fun k => w272338.2 (w570836 k)⟩ w498977 w329916
  obtain ⟨w686700, w142434, -, w066700, w490631, -⟩ := w403388
  rw [← hc1, ← hc3] at w855222 w959069
  rw [← hc3] at w686700 w066700
  set w236054 := w544777 (𝒢.z.val ∘ f) (𝒢.w581994 u f) If with w344452
  set w737117 := w544777 (𝒢.z.val ∘ ξ) (𝒢.w581994 v ξ) w570836 with w975856
  have w726941 : w205455.map 𝒢.z.val = w236054⁻¹ := w823071
  have w879079 : w996845.map 𝒢.z.val = w737117⁻¹ := w142434
  set u' : β → Derivation ℚ 𝒢.K 𝒢.K := fun b => ∑ b', w205455 b b' • u b' with hu'
  set w809457 : Fin r → Derivation ℚ 𝒢.K 𝒢.K := fun k => ∑ i, w996845 k i • v i with w087302
  set W : Fin r → ι → 𝒢.K := fun k l => w809457 k (ξ l) / ξ l with w591657
  set h : β → ι → 𝒢.K := fun b l =>
    u' b (ξ l) / ξ l - ∑ k, u' b (ξ (w570836 k)) / ξ (w570836 k) * W k l with w730680
  have hW : ∀ i l, v i (ξ l) / ξ l = ∑ k, v i (ξ (w570836 k)) / ξ (w570836 k) * W k l :=
    fun i l => w216939 v w996845 ξ w570836 w218222 w490631 i l
  have w051146 : ∀ b m, 𝒢.w799124 X L1 (u' b (f m)) := fun b m =>
    w831488 ▸ hD w763331 _ _ (by omega) (by omega) (hfR m) fun i => w262360 ▸ w959069.2 b i
  have w827591 : ∀ b l, 𝒢.w799124 X L1 (u' b (ξ l)) := fun b l =>
    w831488 ▸ hD w763331 _ _ (by omega) (by omega) (w448493 l) fun i => w262360 ▸ w959069.2 b i
  have w643010 : ∀ k l, 𝒢.w799124 X L1 (w809457 k (ξ l)) := fun k l =>
    w831488 ▸ hD w763331 _ _ (by omega) (by omega) (w448493 l) fun i => w546358 (by omega) (w066700.2 k i)
  have hfI : ∀ m, 𝒢.w799124 X L1 (f m)⁻¹ := fun m =>
    w546358 (by omega) (hInv w763331 _ (by omega) (by omega) (hfR m))
  have w293047 : ∀ l, 𝒢.w799124 X L1 (ξ l)⁻¹ := fun l =>
    w546358 (by omega) (hInv w763331 _ (by omega) (by omega) (w448493 l))
  have w939040 : ∀ b m, 𝒢.w799124 X L2 (u' b (f m) / f m) := fun b m => by
    rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (w051146 b m) (hfI m)
  have w255358 : ∀ b l, 𝒢.w799124 X L2 (u' b (ξ l) / ξ l) := fun b l => by
    rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (w827591 b l) (w293047 l)
  have w638893 : ∀ k l, 𝒢.w799124 X L2 (W k l) := fun k l => by
    simp only [w591657]; rw [div_eq_mul_inv, hL2]; exact hMul L1 (by omega) (w643010 k l) (w293047 l)
  have w180800 : ∀ b l, 𝒢.w799124 X w024037 (h b l) := fun b l => by
    have h1 : ∀ k, 𝒢.w799124 X w556393 (u' b (ξ (w570836 k)) / ξ (w570836 k) * W k l) := fun k => by
      rw [w643367]; exact hMul L2 (by omega) (w255358 b (w570836 k)) (w638893 k l)
    have h2 := w888360 𝒢 (fun L' => (w064394 F 𝒢 a' X L').2.2.2.1) w861954 w916769 hX
      (fun k => u' b (ξ (w570836 k)) / ξ (w570836 k) * W k l) Finset.univ w556393 (by omega)
      fun k _ => h1 k
    rw [Finset.card_univ, Fintype.card_fin, ← hR1] at h2
    have h3 := hSub (w556393 + w588463) (by omega) (w546358 (by omega) (w255358 b l)) h2
    exact w546358 (by omega) h3
  have w893029 : ∀ b m, u b (f m) ∈ 𝒢.z.A := fun b m => (w533868 b m).1
  have w182325 : ∀ b l, u b (ξ l) ∈ 𝒢.z.A := fun b l =>
    (w831488 ▸ hD w763331 _ _ (by omega) (by omega) (w448493 l) fun i => w546358 (by omega) (huF.2 b i)).1
  have w319229 : ∀ i l, v i (ξ l) ∈ 𝒢.z.A := fun i l => (w338518 i l).1
  have hrf : 𝒢.w581994 u' f = w236054⁻¹ * 𝒢.w581994 u f := by
    rw [← w726941]; exact 𝒢.w907383 w205455 u f (fun b b' => (w855222 b b').1) w893029
  have w117374 : 𝒢.w581994 u' ξ = w236054⁻¹ * 𝒢.w581994 u ξ := by
    rw [← w726941]; exact 𝒢.w907383 w205455 u ξ (fun b b' => (w855222 b b').1) w182325
  have hrv : 𝒢.w581994 w809457 ξ = w737117⁻¹ * 𝒢.w581994 v ξ := by
    rw [← w879079]; exact 𝒢.w907383 w996845 v ξ (fun k i => (w686700 k i).1) w319229
  have w247319 : ∀ b m, 𝒢.z.val (u' b (f m) / f m) = (w236054⁻¹ * 𝒢.w581994 u f) b m / (𝒢.z.val ∘ f) m :=
    fun b m => by
      rw [(v834441 𝒢.z 𝒢.isLocal (w051146 b m).1 (hfA m).1 (hfA m).2).2, ← hrf]; rfl
  have hqv : ∀ b l, 𝒢.z.val (u' b (ξ l) / ξ l) = (w236054⁻¹ * 𝒢.w581994 u ξ) b l / 𝒢.z.val (ξ l) :=
    fun b l => by
      rw [(v834441 𝒢.z 𝒢.isLocal (w827591 b l).1 (w892859 l).1 (w892859 l).2).2, ← w117374]; rfl
  have w133151 : ∀ k l, 𝒢.z.val (W k l) = (w737117⁻¹ * 𝒢.w581994 v ξ) k l / (𝒢.z.val ∘ ξ) l := fun k l => by
    simp only [w591657]
    rw [(v834441 𝒢.z 𝒢.isLocal (w643010 k l).1 (w892859 l).1 (w892859 l).2).2, ← hrv]; rfl
  have w527667 : ∀ b l, 𝒢.z.val (h b l) = (w236054⁻¹ * 𝒢.w581994 u ξ) b l / 𝒢.z.val (ξ l) -
      ∑ k, (w236054⁻¹ * 𝒢.w581994 u ξ) b (w570836 k) / 𝒢.z.val (ξ (w570836 k)) *
        ((w737117⁻¹ * 𝒢.w581994 v ξ) k l / 𝒢.z.val (ξ l)) := fun b l => by
    have hm : ∀ k, u' b (ξ (w570836 k)) / ξ (w570836 k) * W k l ∈ 𝒢.z.A := fun k =>
      𝒢.z.A.mul_mem (w255358 b (w570836 k)).1 (w638893 k l).1
    simp only [w730680]
    rw [v701206 𝒢.z (w255358 b l).1 (v082918 𝒢.z _ _ fun k _ => hm k).1,
      (v082918 𝒢.z _ _ fun k _ => hm k).2, hqv]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [v939105 𝒢.z (w255358 b (w570836 k)).1 (w638893 k l).1, hqv, w133151]
    rfl
  set C' : Fin r → F := -((fun k => ((Rat.cast ∘ C) ᵥ* 𝒢.w581994 u ξ) (w570836 k) / 𝒢.z.val (ξ (w570836 k))) ᵥ*
    w737117⁻¹) with hC'
  have w255928 : ∀ l, B C' l = ∑ b, A (If b) * 𝒢.z.val (h b l) := fun l => by
    have e := w440619 (𝒢.z.val ∘ f) (𝒢.z.val ∘ ξ) (𝒢.w581994 u f) (𝒢.w581994 u ξ) (𝒢.w581994 v ξ) If
      w570836 hIf (Rat.cast ∘ C) l
    simp only [Function.comp_apply] at e
    simp only [B, A, w527667]
    rw [← w975856] at e
    rw [← w344452] at e
    exact e
  have hgb : ∀ b m, w (𝒢.z.val (u' b (f m) / f m)) ≤ 1 := fun b m => by rw [w247319]; exact w462285 b m
  have w703229 : ∀ k l, w (𝒢.z.val (W k l)) ≤ 1 := fun k l => by rw [w133151]; exact w732358 k l
  have w771463 : ∀ O : ValuationSubring (AlgebraicClosure 𝒢.K),
      (∀ q : ℚ, (q : AlgebraicClosure 𝒢.K) ∈ O) →
      ∀ j : ℕ, 0 < j → j ≤ w314825 r a → O.valuation (j : AlgebraicClosure 𝒢.K) = 1 :=
    fun O hQ j hj _ => by
      have h1 : (j : AlgebraicClosure 𝒢.K) ∈ O := by simp
      have h2 : (j : AlgebraicClosure 𝒢.K)⁻¹ ∈ O := by simpa using hQ (j : ℚ)⁻¹
      have hj0 : (j : AlgebraicClosure 𝒢.K) ≠ 0 := by exact_mod_cast hj.ne'
      have w860464 := (O.valuation_le_one_iff _).mpr h1
      have h2' := (O.valuation_le_one_iff _).mpr h2
      refine le_antisymm w860464 (not_lt.mp fun hlt => ?_)
      have := mul_lt_one_of_lt_of_le hlt h2'
      rw [← map_mul, mul_inv_cancel₀ hj0, map_one] at this
      exact lt_irrefl _ this
  refine ⟨fun d hd hA => ⟨C', fun l => ?_⟩, fun q hq hnq hna hwq hA => ⟨C', fun l => ?_⟩⟩
  ·
    have hbound : ∀ b, w (𝒢.z.val (h b l)) ≤ (X : ℝ) ^ ((d + 1) * size (w024037 + w353121 a' 4)) := by
      intro b
      set y' : Fin N ⊕ (Fin r × ι) → 𝒢.K :=
        Sum.elim (fun m => u' b (f m) / f m) (fun p => W p.1 p.2) with hy'
      have hint : IsIntegral (Algebra.adjoin ℚ (Set.range y')) (h b l) :=
        w980190 y' (h b l) fun O hQ hO =>
          w487250 𝒢 w577065 w218222 w686387 (u' b) w570836 W hW O (w771463 O hQ)
            (fun m => hO (Sum.inl m)) (fun k l' => hO (Sum.inr (k, l'))) l
      have hμ : card (Fin N ⊕ (Fin r × ι)) ≤ a' := by
        simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        exact w719912 (by simpa using hfU.1) w272338.1 (by omega) hb2
      refine hIB F 𝒢 a' X w024037 d _ y' (h b l) w w861954 (by omega) hX hμ ?_ (w180800 b l) hint hd ?_
      · rintro (m | ⟨k, l'⟩)
        · exact w546358 (by omega) (w939040 b m)
        · exact w546358 (by omega) (w638893 k l')
      · rintro (m | ⟨k, l'⟩)
        · exact hgb b m
        · exact w703229 k l'
    have hS : card β * X ^ ((d + 1) * size (w024037 + w353121 a' 4)) ≤
        (X ^ size (L + w353121 a' 6)) ^ (d + 1) := by
      set S := size (w024037 + w353121 a' 4)
      have h1 : card β ≤ X ^ S := w611876 hX (by rw [← w148024]; omega)
      have h2 : 2 * S ≤ size (L + w353121 a' 6) :=
        (w487126 _).trans (w666759 (by rw [← w148024, ← w833170]; omega))
      calc card β * X ^ ((d + 1) * S) ≤ X ^ S * X ^ ((d + 1) * S) := Nat.mul_le_mul_right _ h1
        _ = X ^ (S + (d + 1) * S) := (pow_add _ _ _).symm
        _ ≤ X ^ ((d + 1) * size (L + w353121 a' 6)) := Nat.pow_le_pow_right (by omega) (by
          have e0 : S ≤ (d + 1) * S := Nat.le_mul_of_pos_left S (Nat.succ_pos d)
          have e1 : (d + 1) * (2 * S) = (d + 1) * S + (d + 1) * S := by ring
          have e2 : (d + 1) * (2 * S) ≤ (d + 1) * size (L + w353121 a' 6) := Nat.mul_le_mul_left _ h2
          omega)
        _ = (X ^ size (L + w353121 a' 6)) ^ (d + 1) := by rw [← pow_mul, mul_comm]
    rw [w255928]
    calc w (∑ b, A (If b) * 𝒢.z.val (h b l)) ≤ ∑ b, w (A (If b) * 𝒢.z.val (h b l)) :=
          AbsoluteValue.sum_le _ _ _
      _ ≤ ∑ _b : β, (X : ℝ) ^ ((d + 1) * size (w024037 + w353121 a' 4)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [map_mul]
          exact (mul_le_of_le_one_left (w.nonneg _) (hA (If b))).trans (hbound b)
      _ = (card β : ℝ) * (X : ℝ) ^ ((d + 1) * size (w024037 + w353121 a' 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by exact_mod_cast hS
  ·
    obtain ⟨O, 𝒲, -, hO⟩ := w755951 𝒢.K F 𝒢.z (w314825 r a) q 0 w 𝒢.isLocal hq (by omega) hna hwq
      (by simp)
    have w143091 : ∀ g ∈ 𝒢.z.A, (w (𝒢.z.val g) ≤ 1 ↔ algebraMap 𝒢.K (AlgebraicClosure 𝒢.K) g ∈ O) :=
      fun g hg => (hO g hg).1
    have w420040 : ∀ b, w (𝒢.z.val (h b l)) ≤ 1 := fun b =>
      (w143091 _ (w180800 b l).1).mpr (w487250 𝒢 w577065 w218222 w686387 (u' b) w570836 W hW O 𝒲.nat
        (fun m => (w143091 _ (w939040 b m).1).mp (hgb b m)) (fun k l' => (w143091 _ (w638893 k l').1).mp (w703229 k l'))
        l)
    rw [w255928]
    refine w088269 w hna _ _ fun b _ => ?_
    rw [map_mul]
    exact (mul_le_mul (hA (If b)) (w420040 b) (w.nonneg _) zero_le_one).trans (one_mul 1).le

end w439130.V.w121505
