import P.M43741
import P.M29319
import P.M38281

set_option autoImplicit false
noncomputable section
namespace w957154.A
open MvPolynomial MeasureTheory Filter w955610
open w265859.w056596 (w265480 v439092)
def w773707 (τ : v298013) (S S' : w911996 ℂ) (e : S.ι ≃ S'.ι) : Prop := S'.d = S.d ∧ S'.n = S.n ∧ S'.I = (w317241 τ S.I).map (rename e : S.R →ₐ[ℂ] S'.R) ∧
  ∀ i, S'.F (e i) = rename e (w731930 τ S.F i)
def w158688 (A : w574571) {ι I : Type} (p : Ideal (v921748 ι)) (S : I → w911996 ℂ) (s : ∀ i, (S i).ι → v921748 ι) : Prop :=
  ∀ ε > (0 : ℝ), ∃ᶠ x in gen p, ∀ i, ∀ᶠ l in atTop, A.h ((S i).v987712^[l] (ev (s i) x)) ≤ ε * (S i).d ^ l
def w077166 : Prop := ∀ (A : w574571) (W : W.w689164) (O : W.V) (K : W.F) (m : w957154.W.w558391 W.s W.d K), w957154.W.v527894 O → w957154.W.w465957 (fun _ _ x => A.h x) O m →
  (K = ⊤ → w957154.W.v721114 (fun _ _ x => A.h x) O) ∧ ∀ D, w957154.W.w137743 O m.y D → ∀ n (K' : Fin n → W.F) (m' : ∀ i, w957154.W.w558391 W.s W.d (K' i)) (P : ∀ i, (m' i).S.ι → m.S.R),
    (∀ i, (∃ e, ∀ j, (P i j).IsHomogeneous e) ∧ (∃ j, P i j ∉ D) ∧ ∃ c : W.Ω, (m' i).y = c • fun j => aeval m.y (P i j)) → w158688 A D (fun i => (m' i).S) P
def w136927 : Prop := ∀ A : w574571, W.v441779 fun _ _ x => A.h x
def w749181 : Prop := ∀ (A : w574571) (S : w911996 ℂ) o r (p : Ideal S.R), S.I ≤ p → Z.w996845 r p o → (∀ a, ∀ b > 0, ⨅ j, S.push^[a + b * j] p = S.I) →
  w158688 A p (fun _ : Unit => S) (fun _ => X) → ∀ᵐ τ ∂A.P, ∀ S' e G, w773707 τ S S' e → w265480 S' G → Z.w992674 S' G (e o) r ((w317241 τ p).map (rename e : S.R →ₐ[ℂ] S'.R))
def w005042 : Prop := w572055 fun ι _ p r => ∀ (A : w574571) (I : Type) [Fintype I] (S : I → w911996 ℂ) (s : ∀ i, (S i).ι → v921748 ι) (σ : v921748 ι) (i₀ : I), σ ∉ p → (∃ D, ∀ i, ∃ a > 0, (S i).d ^ a = D) →
  (∀ i, ∀ x ∈ w142202 p, eval x σ ≠ 0 → ev (s i) x ∈ v439092 (S i)) → w524132 p (s i₀) → w158688 A p S s → ∀ᵐ τ ∂A.P, ∀ (S' : I → w911996 ℂ) (e : ∀ i, (S i).ι ≃ (S' i).ι)
    (G : ∀ i, ((S' i).ι → ℂ) → ℝ), (∀ i, w773707 τ (S i) (S' i) (e i) ∧ w265480 (S' i) (G i)) → let Y := {x ∈ w142202 (w317241 τ p) | eval x (map (τ : ℂ →+* ℂ) σ) ≠ 0}
      let u := fun i x => G i (ev (w731930 τ (s i)) x ∘ (e i).symm)
      ∀ φ : Fin r → I, ∃ c : NNReal, Z.w317680 Y (u ∘ φ) = c • Z.w317680 Y fun _ : Fin r => u i₀
def w082515 {N d : ℕ} (f : w848704.w201436 ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) (W : W.w689164) (O : W.V) (a b : ℕ) (x : Fin (N + 1) → W.Ω) : Prop :=
  0 < b ∧ W.d = d ^ b ∧ w957154.W.v510590 (v343061 x) = ⊤ ∧ (∃ c : W.Ω, W.s ∘ x = c • (fun w i => aeval w (f.F i))^[b] x) ∧ w957154.W.v527894 O ∧
    ∃ D, w957154.W.w137743 O x D ∧ ∀ e (P : v921748 (Fin (N + 1))), P.IsHomogeneous e → (P ∈ D ↔ ∀ y ∈ f.v987712^[a] '' Y, eval y P = 0)
def w498812 : Prop := ∀ N d (f : w848704.w201436 ℂ N d) Y, 2 ≤ d → w848704.w667230 Y → ∃ W O a b x, w082515 f Y W O a b x
def w349106 {d : ℕ} (W : W.w689164) (C : w915899 d) (y : C.κ → W.Ω) : Prop := y ≠ 0 ∧ C.J ≤ w001567 ℂ y ∧ ∃ a b, 0 < a ∧ d ^ a = W.d ^ b ∧ ∃ c : W.Ω, ⇑(W.s ^ b) ∘ y = c • (fun w i => aeval w (C.F i))^[a] y
def w915041 : Prop := ∀ (A : w574571) (W : W.w689164) (O : W.V) d d' (C : w915899 d) (C' : w915899 d') y y', 2 ≤ d → 2 ≤ d' → w957154.W.v527894 O → w349106 W C y → w349106 W C' y' → v343061 y' ⊆ w957154.W.v510590 (v343061 y) →
  ∀ j j' D, y j ≠ 0 → y' j' ≠ 0 → w082618 O (Sum.elim (y · / y j) (y' · / y' j')) D → ∃ c : ℝ, ∀ δ > 0, ∀ᶠ z in gen D, v674267 A C' (z ∘ .inr) ≤ c * v674267 A C (z ∘ .inl) + δ
def w176785 : Prop := ∀ S : w911996 ℂ, (∀ x ∈ w142202 S.I, ∀ c : ℂ, c • x ∈ w142202 S.I) ∧ Set.MapsTo (ev S.F) (w142202 S.I) (w142202 S.I) ∧ (∀ x ∈ w142202 S.I, ev S.F x = 0 → x = 0) ∧
  ∀ G, w265480 S G → ∀ x ∈ v439092 S, G x = w779923 S.F S.d x
def w648139 : Prop := w261321 → w390190 → w370465 → v549765 → w176785 → w915041 → w077166
def w993493 : Prop := ∀ (A : w574571) N d (f : w848704.w201436 ℂ N d) Y W O a b x, 2 ≤ d → w848704.w667230 Y → w581559 A f Y → w082515 f Y W O a b x → w957154.W.v721114 (fun _ _ x => A.h x) O
def w572515 : Prop := w261321 → w390190 → w370465 → v549765 → w176785 → w915041 → w993493
def w885102 : Prop := w159674 fun A _ _ _ _ d p r C s => ∀ δ σ μ, σ ∉ p → (∀ i, ∀ x ∈ w142202 p, eval x σ ≠ 0 → ev (s i) x ≠ 0) → w524132 p (w401430 C s 0) → w748890 (v657442 p (w401430 C s 0)) r δ →
  w085283 A p (w942729 A p C s) μ → ∀ᵐ τ ∂A.P, let Y := {x ∈ w142202 (w317241 τ p) | eval x (map (τ : ℂ →+* ℂ) σ) ≠ 0}; let u := fun i z => w779923 (w731930 τ (C i).F) d (ev (w731930 τ (s i)) z)
    Z.v973332 r Y ∧ (∀ i, Z.w435135 Y (u i)) ∧ (Z.w317680 Y fun (_ : Fin r) z => ∑ i, u i z) = δ • μ τ
def w775187 : Prop := ∀ (ι : Type) [Fintype ι] (F : ι → v921748 ι) (p : Ideal (v921748 ι)) o, ∃ c, ∀ n, w833928 c ((Ideal.comap (bind₁ F))^[n] p ⊔ .span {X o - 1})
def w520556 : Prop := ∀ (A : w574571) d (C : w915899 d) o r N (p : Ideal (v921748 C.κ)), 2 ≤ d → Z.w996845 r p o → Z.w996845 N C.J o → (∀ a, ∀ b > 0, ⨅ j, (Ideal.comap (bind₁ C.F))^[a + b * j] p = C.J) →
  (∀ ε > 0, ∃ᶠ x in gen p, v674267 A C x < ε) → ∀ᵐ τ ∂A.P, let G := w779923 (w731930 τ C.F) d
    let μ := fun r p => (Z.w317680 (Z.v276258 (w317241 τ p) o) (fun _ : Fin r => G) Set.univ)⁻¹ • Z.w317680 (Z.v276258 (w317241 τ p) o) fun _ : Fin r => G
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ K.w152664 Set.univ atTop
      (fun M => (φ M : ENNReal)⁻¹ • ∑ n ∈ Finset.range (φ M), (μ r p).map fun x => Z.w962180 o ((ev (w731930 τ C.F))^[n] x)) (μ N C.J)
def w052681 : Prop := w261321 → w390190 → w370465 → v549765 → w710439 → w892165 → w329354 → w220669 → w832396 → w121271 → w943397 → w885102 → w775187 → K.w018890 → K.w961900 → K.w218758 → w520556
def w417766 : Prop := w261321 → w370465 → v549765 → w896220 → w176785 → K.w961900 → Z.w804172 → w520556 → w749181
def w224604 : Prop := ∀ d (C : w915899 d), 2 ≤ d → ∀ a > 0, ∃ F : C.κ → v921748 C.κ, (∀ k, (F k).IsHomogeneous (d ^ a)) ∧ (∀ τ, ev (w731930 τ F) = (ev (w731930 τ C.F))^[a]) ∧
  ∀ x ∈ w142202 C.J, x ≠ 0 → (∀ τ : v298013, w779923 (w731930 τ F) (d ^ a) (τ ∘ x) = w779923 (w731930 τ C.F) d (τ ∘ x)) ∧
    ∀ A : w574571, Tendsto (fun l => A.h ((ev F)^[l] x) / (d ^ a : ℕ) ^ l) atTop (nhds (v674267 A C x))
def w215315 : Prop := w224604 → w896220 → w261321 → w370465 → v549765 → w648548 → w329354 → w383877 → w832396 → w176785 → w885102 → K.w018890 → K.w961900 → K.w218758 → K.w916260 → Z.w635875 → w005042
end w957154.A
