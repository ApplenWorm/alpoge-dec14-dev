module
public import P.M03559
import P.M67785
import P.M89178
import P.M54249
import P.M62551
import P.M94857
import P.M89781
import P.M01722
import P.M17797
import P.M74183
import P.M70893
import P.M52545

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w495863

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

private def w602251 (G : Type) (κ m : ℕ) : G × w536022 κ m ≃ w049437 G κ m where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun α := (α.1.1, (α.1.2, α.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def w125385 (G : Type) (κ m N₁ : ℕ) : (w049437 G κ m → ZMod N₁) ≃ (G → w536022 κ m → ZMod N₁) where
  toFun D g β := D ((g, β.1), β.2)
  invFun F α := F α.1.1 (α.1.2, α.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem w174188 {w : w883580.w178017} {G Γ : Type} [Fintype G] [DecidableEq G] [Fintype Γ] (lam : ℝ≥0)
    (u : w889322 w Γ) (A : w131897 → G → Γ) (hA : w369767 A) :
    (w889322.v361912 fun _ : G => v477383.w062687 lam id u).Y A =
      (v477383.add (w889322.w780036 lam) (w889322.v361912 fun _ : G => u)).Y A := by
  set Z : G → w131897 → Γ := fun g o => A o g with w508491
  obtain ⟨w512847, w418712⟩ := w834876.1 (show w369767 fun o g => Z g o from hA)
  have hI : Indep (fun ω g => Z g ω) (fun _ : w131897 => ()) := v724198.w873154 (Loc.v361912 w418712.1)
  have hC : ∀ g, w848504 (w816920 w.A (Z g)) := fun g => w471628 w.A (Z g)
  have hN : ∀ g, ∀ y ∈ w816920 w.A (Z g), w521195 y ∧ v050344 (Z g) y := fun g y hy => ⟨w518011 hy.2, hy.1⟩
  have hu : ∀ g, u.Y (Z g) ∈ w816920 w.A (Z g) := fun g => ⟨u.fix _ (w512847 g), u.mean _ (w512847 g)⟩
  have hp : ∀ g, (w889322.w780036 (w := w) lam).Y (Z g) ∈ w816920 w.A (Z g) := fun g =>
    ⟨(w889322.w780036 lam).fix _ (w512847 g), (w889322.w780036 lam).mean _ (w512847 g)⟩
  have hr := (w890687 (W := w.A.tow058570) w418712 hI hC hN hu hp (w648824.w662499.w918122 (w := w) _)
    (w648824.w662499.w918122 (w := w) _)).2.2.2
  have hF : w381257 Finset.univ (fun g => lam • w851296 w.A.tow058570 (Z g)) =
      lam • w851296 w.A.tow058570 (fun ω g => Z g ω) := by
    rw [← w231015 w.A.tow058570 w418712 w418712.1, w883580.w392675, w883580.w024786]
    simp only [Pi.one_apply, one_smul]
  show (w381257 Finset.univ fun g => u.Y (Z g) ⊞₂ lam • w851296 w.A.tow058570 fun o => id (Z g o)) =
    lam • w851296 w.A.tow058570 A ⊞₂ w381257 Finset.univ fun g => u.Y (Z g)
  have hr' : (w381257 Finset.univ fun g => u.Y (Z g) ⊞₂ lam • w851296 w.A.tow058570 fun o => id (Z g o)) =
      w381257 Finset.univ (fun g => u.Y (Z g)) ⊞₂ w381257 Finset.univ (fun g => lam • w851296 w.A.tow058570 (Z g)) :=
    hr.symm
  rw [hr', hF, w661912]

private theorem w953840 {w : w883580.w178017} {G : Type} [Fintype G] [DecidableEq G] {κ m N₁ : ℕ} [NeZero N₁]
    (y : w049437 G κ m → w889322 w (ZMod N₁)) (a : ℝ≥0) (X : w131897 → w049437 G κ m → ZMod N₁) (hX : w369767 X) :
    (v477383.v663963 (w125385 G κ m N₁) (v477383.w546029 _)
        (w889322.v361912 fun g : G => w889322.smul a (w889322.v361912 fun β : w536022 κ m => y ((g, β.1), β.2)))).Y X =
      (w889322.smul a (w889322.v361912 y)).Y X := by
  set V : w049437 G κ m → w131897 → ZMod N₁ := fun α o => X o α with w885043
  obtain ⟨hV, w418712⟩ := w834876.1 (show w369767 fun o α => V α o from hX)
  obtain ⟨𝒦, hK, hmem, -⟩ := w525773 (W := w.A.tow058570) w418712 (x := fun α => (y α).Y (V α))
    (fun α => ⟨w518011 ((y α).mean _ (hV α)), (y α).fix _ (hV α)⟩)
  show (w381257 Finset.univ fun g => a • w381257 Finset.univ fun β : w536022 κ m => (y ((g, β.1), β.2)).Y (V ((g, β.1), β.2))) =
    a • w381257 Finset.univ fun α => (y α).Y (V α)
  have e1 : w381257 Finset.univ (fun α => (y α).Y (V α)) =
      w381257 Finset.univ fun g : G => w381257 Finset.univ fun β : w536022 κ m => (y ((g, β.1), β.2)).Y (V ((g, β.1), β.2)) := by
    rw [hK.w909269 (w602251 G κ m).toEmbedding (fun α => hmem α)
      (fun α hα => absurd ⟨(w602251 G κ m).symm α, (w602251 G κ m).apply_symm_apply α⟩ hα)]
    exact hK.w010747 (fun q => hmem _)
  rw [e1, w357961.w080701.w024786]

theorem w060968 {w : w883580.w178017} {G : Type} [Fintype G] [DecidableEq G] [Nonempty G] {κ m N N₁ : ℕ}
    [NeZero N] [NeZero N₁] (𝓔 : Finset (w536022 κ m → ℤ)) (u : w889322 w (w799124 𝓔 N))
    (y : w049437 G κ m → w889322 w (ZMod N₁)) (a lam : ℝ≥0) (δ : ℝ)
    (h : ∀ g : G, Le (w137588 (𝓔 := 𝓔) (N₁ := N₁)) u
      (w889322.smul a (w889322.v361912 fun β : w536022 κ m => y ((g, β.1), β.2))) δ) :
    Le (w466676 𝓔 N N₁) (w889322.v361912 fun _ : G => v477383.w062687 lam id u)
      (v477383.add (w889322.w780036 lam) (w889322.smul a (w889322.v361912 y))) (√(Fintype.card G) * δ) := by
  classical
  have hpi := v477383.w361091 (act := fun _ : G => w137588 (𝓔 := 𝓔) (N₁ := N₁)) (F := fun _ : G => u)
    (G := fun g => w889322.smul a (w889322.v361912 fun β : w536022 κ m => y ((g, β.1), β.2))) (δ := fun _ => δ) h
  have hc0 := v477383.w854150 hpi (v477383.w546029 (w125385 G κ m N₁))
  have hc : Le (w466676 𝓔 N N₁) (w889322.v361912 fun _ : G => u)
      (v477383.v663963 (w125385 G κ m N₁) (v477383.w546029 _)
        (w889322.v361912 fun g : G => w889322.smul a (w889322.v361912 fun β : w536022 κ m => y ((g, β.1), β.2))))
      (√(∑ _ : G, δ ^ 2)) := hc0
  have hn : v477383.w623087 (v477383.v663963 (w125385 G κ m N₁) (v477383.w546029 _)
        (w889322.v361912 fun g : G => w889322.smul a (w889322.v361912 fun β : w536022 κ m => y ((g, β.1), β.2))))
      (w889322.smul a (w889322.v361912 y)) 0 := fun X hX => by rw [w953840 y a X hX, dist_self]
  have hc' := v477383.w958393 hc hn
  have hb : ∀ d, Function.Bijective fun x => w466676 𝓔 N N₁ x d := hc.1
  have hp := v477383.w461069 (w := w) hb lam id id (fun d x => w466676 𝓔 N N₁ x d) (fun d => (hb d).1)
    (fun _ _ => rfl)
  have hp' : Le (w466676 𝓔 N N₁) (w889322.w780036 (w := w) (Γ := G → w799124 𝓔 N) lam)
      (w889322.w780036 (w := w) (Γ := w049437 G κ m → ZMod N₁) lam) 0 := by
    rw [w467935.w389968 lam, w467935.w389968 lam]
    exact hp
  have ha := v477383.v637389 hp' hc'
  have hn2 : v477383.w623087 (v477383.add (w889322.w780036 lam) (w889322.v361912 fun _ : G => u))
      (w889322.v361912 fun _ : G => v477383.w062687 lam id u) 0 := fun A hA => by rw [w174188 lam u A hA, dist_self]
  have hl := v477383.w257263 ha hn2
  refine ⟨hl.1, fun A X w611673 => ?_⟩
  have hd := hl.2 A X w611673
  obtain ⟨hA, -, -⟩ := w250976.1 (show w369767 (v908891 A X) from w611673)
  obtain ⟨hA', w577582⟩ := w834876.1 (show w369767 fun o g => A o g from hA)
  obtain ⟨w586492⟩ := ‹Nonempty G›
  obtain ⟨E, hE, w129952⟩ := w264918 (w536022 κ m → ZMod N₁) (w577582.1 w586492)
  have h0 := (h w586492).2 (fun o => A o w586492) E (w250976.2 ⟨hA' w586492, hE, w129952.symm⟩)
  have hδ : 0 ≤ δ := dist_nonneg.trans h0
  refine hd.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hδ]
  ring

end w495863

end w920300.v193216
