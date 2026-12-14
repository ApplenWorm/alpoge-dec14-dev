import P.M32880
import P.M00397
import P.M97322

set_option autoImplicit false
noncomputable section
namespace w957154.w230289
open MvPolynomial Filter Topology w848704 w957154.A
open Function (Injective Surjective Bijective)
abbrev w300491 (N : ℕ) := Fin (N + 1) → ℂ
abbrev w962288 (N M : ℕ) := Fin (N + 1) ⊕ Fin (M + 1) → ℂ
structure w768333 {N d : ℕ} (f : w201436 ℂ N d) where
  (j M : ℕ)
  θ : w201436 ℂ M (d ^ j)
  B : Set (w300491 M)
  H : v178736 θ B
  Γ : Set (w962288 N M)
  hyp : 1 ≤ j ∧ Std H ∧ w052667 Γ ∧ (∀ p ∈ Γ, Sum.elim (f.v987712^[j] (p ∘ .inl)) (θ.v987712 (p ∘ .inr)) ∈ Γ) ∧ (· ∘ Sum.inr) '' Γ = B ∧ dim Γ = dim ((· ∘ Sum.inl) '' Γ) + 1
section
variable {N d : ℕ} {f : w201436 ℂ N d} (G : w768333 f)
def w768333.X : Set (w300491 N) := (· ∘ Sum.inl) '' G.Γ
def w768333.w878349 (Y : Set (w300491 N)) (Z : Set (w962288 N G.M)) : Prop := let S := (· ∘ Sum.inr) '' Z
  w052667 Z ∧ Z ⊆ G.Γ ∧ (· ∘ Sum.inl) '' Z = Y ∧ dim Y + dim G.B = dim S + dim G.X ∧ G.H.v502029 S ∧ w486858 (⋃ k, G.θ.v987712^[k] '' S) G.B ∧
    ∃ 𝒜 : Set (AffineSubspace ℂ (V.V G.H × V.U G.H)), 𝒜.Countable ∧ (∀ E ∈ 𝒜, Module.finrank ℂ E.direction + 1 ≤ dim S) ∧ ∀ p, G.H.Φ p ∈ S → ∃ E ∈ 𝒜, p ∈ E
def w768333.w151962 (Y : Set (w300491 N)) (x : w300491 N) : Prop := ∃ (σ : E (dim G.X) → w300491 N) (l : E (dim G.X) → V.V G.H × V.U G.H) (L : Submodule ℂ (V.V G.H × V.U G.H)),
  AnalyticAt ℂ σ 0 ∧ AnalyticAt ℂ l 0 ∧ σ 0 = x ∧ Injective (fderiv ℂ σ 0) ∧ Surjective (fderiv ℂ l 0) ∧ (∀ᶠ w in 𝓝 0, Sum.elim (σ w) (G.H.Φ (l w)) ∈ G.Γ) ∧
    map σ (𝓝[{w | l w - l 0 ∈ L}] 0) = 𝓝[Y] x ∧ v466447 Y x = fderiv ℂ σ 0 '' {v | fderiv ℂ l 0 v ∈ L}
end
def w558847 (P : ∀ {N d : ℕ}, w201436 ℂ N d → Set (w300491 N) → Prop) : Prop := ∀ N d (f : w201436 ℂ N d) Y, 2 ≤ d → w667230 Y → P f Y
def w819637 : Prop := ∀ A, w558847 fun f Y => w581559 A f Y → ∃ G : w768333 f, ∀ g, (∃ p ∈ G.Γ, eval p g ≠ 0) → ∃ n Z, G.w878349 (f.v987712^[n] '' Y) Z ∧ ∃ p ∈ Z, eval p g ≠ 0
def w115447 : Prop := ∀ H, (∀ A n, W.w181230 H (W.v605318 A) n) → W.w906487 H → W.w460411 H → w819637
def w448447 : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (v921748 ι)) k, v973332 p k → ∃ w ∉ p, ∀ x ∈ w142202 p, eval x w ≠ 0 → ∃ γ : E k → ι → ℂ, AnalyticAt ℂ γ 0 ∧ γ 0 = x ∧
  Injective (fderiv ℂ γ 0) ∧ map γ (𝓝 0) = 𝓝[w142202 p] x ∧ ∀ v, v ∈ Set.range (fderiv ℂ γ 0) ↔ ∀ P ∈ p, ∑ i, eval x (pderiv i P) * v i = 0
def w805170 : Prop := w558847 fun f Y => (∀ n, w667230 (f.v987712^[n] '' Y) ∧ dim (f.v987712^[n] '' Y) = dim Y ∧ ∃ w, (∃ y ∈ Y, eval y w ≠ 0) ∧ ∀ x ∈ Y, eval x w ≠ 0 →
    Bijective (fderiv ℂ f.v987712^[n] x) → fderiv ℂ f.v987712^[n] x '' v466447 Y x = v466447 (f.v987712^[n] '' Y) (f.v987712^[n] x)) ∧
  (∀ Y', w667230 Y' → Y ⊆ Y' → dim Y' ≤ dim Y → Y = Y') ∧ ∀ x ∈ Y, ∀ O ∈ 𝓝[Y] x, w486858 O Y
def w827907 : Prop := w558847 fun f Y => ∀ x ∈ f.w394446 Y, x ≠ 0 → (∀ k, Bijective (fderiv ℂ f.v987712^[k] x)) ∧ ∃ a, ∃ π > 0, ∀ b ≥ a, ∀ k, ∃ c : ℂ, c ≠ 0 ∧
  f.v987712^[b + π * k] x = c • f.v987712^[b] x ∧ fderiv ℂ f.v987712^[b + π * k] x '' v466447 Y x = fderiv ℂ f.v987712^[b] x '' v466447 Y x
def w832119 : Prop := ∀ N d (f : w201436 ℂ N d) (G : w768333 f), 2 ≤ d → ∃ g, (∃ p ∈ G.Γ, eval p g ≠ 0) ∧ ∀ Y Z, G.w878349 Y Z → (∃ p ∈ Z, eval p g ≠ 0) →
  ∃ w, (∃ y ∈ Y, eval y w ≠ 0) ∧ ∀ x ∈ Y, eval x w ≠ 0 → G.w151962 Y x
def w616915 : Prop := ∀ N M k (Γ : Set (w962288 N M)) (γ : ℕ → E k → w300491 N) (η : ℕ → E k → w300491 M) x, w052667 Γ → dim Γ = k + 1 →
  (∀ i, AnalyticAt ℂ (γ i) 0 ∧ AnalyticAt ℂ (η i) 0 ∧ γ i 0 = x ∧ Injective (fderiv ℂ (γ i) 0) ∧ ∀ᶠ w in 𝓝 0, Sum.elim (γ i w) (η i w) ∈ Γ) →
    ∃ i i', i < i' ∧ ∃ h : E k → E k, AnalyticAt ℂ h 0 ∧ h 0 = 0 ∧ ∀ᶠ w in 𝓝 0, γ i' w = γ i (h w) ∧ ∃ c : ℂ, η i' w = c • η i (h w)
def w793860 : Prop := w558847 fun f Y => ∀ (G : w768333 f) x, x ∈ Y → G.w151962 Y x → x ∈ f.w394446 Y → f.v930451 Y
def w825979 : Prop := w558847 fun f Y => w486858 (f.w394446 Y) Y → (∀ n, ∃ x ∈ Y, Bijective (fderiv ℂ f.v987712^[n] x)) ∧ w486858 f.w946676 Y ∧
  ∀ n, w486858 (f.w394446 (f.v987712^[n] '' Y)) (f.v987712^[n] '' Y)
def w133997 : Prop := w558847 fun f Y => f.v930451 Y → (∀ n, ∃ x ∈ Y, Bijective (fderiv ℂ f.v987712^[n] x)) → w486858 (f.w394446 Y) Y
def w722932 : Prop := w301972 fun {_ _ θ _} H => Std H → ∀ S, H.v502029 S → ∀ m > 0, ∀ c : ℂ, H.φ ^ m = c • 1 → θ.v930451 S
def w393611 : Prop := w558847 fun f Y => ∀ (G : w768333 f) Z, G.w878349 Y Z → G.θ.v930451 ((· ∘ Sum.inr) '' Z) → f.v930451 Y

theorem w541131 {N d n : ℕ} {f : w201436 ℂ N d} {Y} (h : f.v930451 (f.v987712^[n] '' Y)) : f.v930451 Y :=
  let ⟨a, b, l, e⟩ := h
  ⟨a + n, b + n, by omega, by simpa only [Function.iterate_add, Set.image_comp] using e⟩
theorem w051805 (ex : w140175) (w942729 : P.w658972) (w785716 : w819637) (pu : w805170) (ch : w832119) (en : w793860) (w807418 : w825979) (w601501 : w133997) : w831937 := by
  refine fun N d f hd Y y => ⟨fun h => ?_, fun h => w601501 N d f Y hd y h.1 h.2⟩
  obtain ⟨b, p, q⟩ := w807418 N d f Y hd y h
  obtain ⟨A, -⟩ := ex
  obtain ⟨G, hG⟩ := w785716 A N d f Y hd y (w942729 A N d f Y hd y p)
  obtain ⟨g, w586492, hg⟩ := ch N d f G hd
  obtain ⟨n, Z, o, z⟩ := hG g w586492
  obtain ⟨w, ⟨u, w292639, u0⟩, hw⟩ := hg _ Z o z
  refine ⟨w541131 (n := n) (by_contra fun t => u0 (q n w (fun x hx => by_contra fun k => t ?_) u w292639)), b⟩
  exact en N d f _ hd ((pu N d f Y hd y).1 n).1 G x hx.2 (hw x hx.2 k) hx.1
theorem v484181 (ex : w140175) (w942729 : P.w658972) (w785716 : w819637) (pu : w805170) (sp : w722932) (w338389 : w393611) : w870039 := by
  intro N d f hd Y y p
  obtain ⟨A, -⟩ := ex
  obtain ⟨G, hG⟩ := w785716 A N d f Y hd y (w942729 A N d f Y hd y p)
  obtain ⟨j, st, bi, w374330, on, w293545⟩ := G.hyp
  obtain ⟨n, Z, o, -⟩ := hG 1 (bi.1.2.1.imp fun _ h => ⟨h, by simp⟩)
  refine or_iff_not_imp_right.2 fun t => w541131 (w338389 N d f _ hd ((pu N d f Y hd y).1 n).1 G Z o (by_contra fun k => t ?_))
  exact ⟨n, G.j, G.M, G.θ, G.B, G.H, G.Γ, j, bi, w374330, on, w293545, o.2.2.1 ▸ Set.image_mono o.2.1,
    fun m hm c e => k (sp _ _ _ _ G.H (hd.trans (Nat.le_self_pow (by omega) d)) st _ o.2.2.2.2.1 m hm c e)⟩

end w957154.w230289
