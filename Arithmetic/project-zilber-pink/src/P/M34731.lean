import P.M34195
import P.M49056

set_option autoImplicit false
noncomputable section
namespace w581521.w167885
open Matrix w581521.w933418 w128585
open w397618 (w534253 w057085 Is)

structure w445784 {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {T : w534253} (o : w057085 T D) (m : T.w558391) (ε : m.κ ≃ Fin (C.r 3)) (W : w128585 D C s K)
    (ψ : W.F ≃+* T.F) : Prop where
  is : Is o 1 C 3 m ∧ w464112.w900565 C o m ε ∧ W.k = T.k
  cs : ∀ c, T.φ (ψ (algebraMap _ _ c)) = v169275.v990159 T c
  ev : ∀ x a z, W.w820043 (o.pr x) a z ↔ w704916.Val ⊥ x (ψ a) z
  pi : ∀ g a, T.φ (ψ (W.π (o.mat g) a)) = T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (ψ a))
  w959335 : ∀ g l, T.φ (ψ (W.ζ (o.mat g) l)) * T.ι T.ν = T.ι (T.ρ g⁻¹ (m.z (ε.symm l)))
def w535948 (Q : ∀ {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {T : w534253} (_ : w057085 T D) (m : T.w558391) (_ : m.κ ≃ Fin (C.r 3)) (W : w128585 D C s K)
    (_ : W.F ≃+* T.F) {l : ℕ} (H : w692049.w555103 s.N l) (N : ℕ), (W.w706838 H N → W.w706838 H N) → Prop) : Prop :=
  ∀ D C s K T o m ε W ψ l H N, w445784 o m ε W ψ → @Q D C s K T o m ε W ψ l H N id
def w262357 : Prop := w535948 fun {D _ _ _ T} o m ε W ψ _ _ _ _ => ∀ (V : ValuationSubring ℂ) i, W.ζ 1 i ≠ 0 → ∀ a,
  (a ∈ W.Z V.toSubring i ↔ ∃ j, ∃ f ∈ m.A V ⊤, T.v593690 j f ∧ T.φ (ψ a) * T.ι (m.z (ε.symm i)) ^ j = T.ι f) ∧
  (a ∈ W.w473227 (W.Z V.toSubring i) ↔ ∃ j, ∃ f ∈ m.B V ⊥, T.v593690 j f ∧ T.φ (ψ a) * T.ι (m.z (ε.symm i)) ^ j = T.ι f) ∧ ∀ M A, w143928 M →
    w701186.w816164 (D' := D) o 1 M A → (a ∈ W.B V.toSubring M i ↔ ∃ j, ∃ f ∈ m.B V A, T.v593690 j f ∧ T.φ (ψ a) * T.ι (m.z (ε.symm i)) ^ j = T.ι f)
def v191352 : Prop := w535948 fun o m ε W _ _ _ _ F => w568236 (F · |>.loc) ∧ w568236 (F · |>.den) ∧ w568236 (F · |>.pull) ∧ w568236 (F · |>.val) ∧ w568236 (F · |>.w692588) ∧
  w568236 (F · |>.w441847) ∧ w568236 (F · |>.reg) ∧ w568236 (F · |>.w715738) ∧ w568236 (F · |>.sep) ∧ w568236 (F · |>.free) ∧ w568236 (F · |>.w225675) ∧ W.w528174 o m ε.symm
def v011509 : Prop := ∀ (D : w063846) (C : D.v410370) T (o : w057085 T D) m, Is o 1 C 3 m → ∃ K₀ : w559729, FiniteDimensional ℚ K₀ ∧ ∀ s K ε (W : w128585 D C s K) ψ l
  (H : w692049.w555103 s.N l) N, w445784 o m ε W ψ → K₀ ≤ K → w568236 (w706838.act (W := W) (H := H) (N := N)) ∧ w568236 (w706838.w955998 (W := W) (H := H) (N := N))
def w800264 : Prop := w535948 fun {D _ _ _ _} o m _ W _ _ _ N F => w568236 (F · |>.fin) → w568236 (F · |>.gen) → w568236 (F · |>.w895915) ∧
  ∀ (V : ValuationSubring ℂ) M A, w143928 M → V.valuation N = 1 → w701186.w816164 (D' := D) o 1 M A → m.w862183 V A → W.w862183 V.toSubring M
def w029086 : Prop := w535948 fun {D _ _ _ _} o m _ W _ _ H N _ => W.w706838 H N → ∀ p (v : v921748 p), v169275.w161820 m v.V p → ¬ p ∣ N → w568236 (w022746.w222038 (W := W) (N := N) (v := v)) ∧
  ((∀ (M : ℕ) A, M.Coprime p → w701186.w816164 (D' := D) o 1 M A → w143928 M → m.w862183 v.V A) → w568236 (w022746.w265926 (W := W) (N := N) (v := v)))
def w771673 : Prop := w704916.w817750 fun {T D} o m => ∀ (C : D.v410370) ε, Is o 1 C 3 m → w464112.w900565 C o m ε → ∀ (N : ℕ) (K₁ : w559729), 0 < N →
  FiniteDimensional ℚ K₁ → ∃ (s : v088177) (l : ℕ) (H : w692049.w555103 s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : w559729) (W : w128585 D C s K) (ψ : W.F ≃+* T.F),
    w464112.w703714 s H μ ∧ N ∣ N₀ ∧ K₁ ≤ K ∧ w445784 o m ε W ψ ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ V : ValuationSubring ℂ, V.valuation p < 1 →
      ∀ a ∈ K, V.valuation a < 1 → a / p ∈ V) ∧ ∀ F : W.w706838 H N₀ → W.w706838 H N₀, w568236 (F · |>.fin) ∧ w568236 (F · |>.gen) ∧ w568236 (F · |>.w511153) ∧
        w568236 (F · |>.w368920) ∧ w568236 (F · |>.w657628) ∧ w568236 (F · |>.fr) ∧ w568236 (F · |>.w754461) ∧ w568236 (F · |>.hk)
def w226589 : Prop := w701186.w337583 → w701186.w193571 → w701186.w907405 → w701186.w992922 → w701186.w270291 → v169275.w211167 → w243304.w147521 → w243304.w828008 → w243304.w481760 → w243304.w909851 → w062823 → w245507 → w262357 → v191352 → v011509 →
  w800264 → w029086 → w771673 → ∀ S, w588762 S → w857780 S

end w581521.w167885
