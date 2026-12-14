import P.M99155
import P.M86607
import P.M91461
import P.M74227
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393
open Matrix w380013 w380013.K w380013.A w380013.w559729
open Lie (v298013)
open w692049 (w555103)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk mk_surjective)
open PowerSeries (C X constantCoeff)
variable {p n l N : ℕ} {R S A B O T k : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing O] [CommRing T] [Field k]
  {H : w555103 n l} {μ : Fin l → ℤ} {φ : A →+* A} {G G' Γ g : w427199 n A}
variable {D : w063846} {𝒞 : D.v410370} [Fact p.Prime] {e : w579524 D 𝒞 p}
def w864799 : Prop := w786381 (w185926 := (w399838.Y.v836415 33)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => w608355 e fun {M} a O _ j φ => ∀ (k : Type) [Field k] [IsAlgClosed k] (ρ : O →+* LaurentSeries k)
  N x G G' Γ₀, Function.Surjective ρ → ρ p = 0 → w682678 e a j x → w419489 ρ x → w394300 e a φ x G → IsUnit (w644965 e.H e.μ G) →
    w102026 p e.H e.μ ⊤ G' → IsUnit (w644965 e.H e.μ G') → w300119 e N Γ₀ → w697109 φ G G' Γ₀ → ∃ a' ∈ e.𝒜 M, ∃ κ ∈ w784683 D p 3, ∃ x' g G₂, w419489 ρ x' ∧
      v298013 e.H.L g ∧ w760293 e N a a' κ j x x' (g * w684781 φ G Γ₀ N) ∧ w394300 e a' φ x' G₂ ∧ w697109 φ (G'.map (φ ^ N : O →+* O)) G₂ g
theorem w588985 (w : w460388) (w410163 : w258687) (un : w494866) (la : w789242) (fb : w010274) (cm : w367044) (lw : w726845) (lt : w890962) (w794211 : w807187) (w292559 : w181655) (w951289 : w953596) (w603763 : w334143)
    (w210497 : w973496) (w510753 : w604362) (ch : w829230) (w357546 : w153586) (w615437 : w089914) (sp : w704743) : w864799 := w581521.w380013.w786381.up (
  w400162 (w575629 (w901604 fb)) <| w400162 (w575629 (w901604 cm)) <| w400162 (w575629 (w901604 lw)) <| w400162 (w575629 lt) <| w400162 (w575629 (w901604 w794211)) <| w400162 w256381 <| w400162 w292559 <| w400162 w951289 <|
    w400162 w603763 <| w400162 w210497 <| w400162 w510753 <| w400162 ch <| w400162 w357546 <| w400162 w615437 <| w400162 sp <| w844077 fun D 𝒞 p _ e _ h3 _ sp _ w615437 _ w357546 _ ch _ w510753 _ w210497 _ w603763 _ w951289 _ w292559
      _ w113447 _ w794211 _ lt _ lw _ cm _ fb M w335936 a m O _ j φ o k _ _ ρ N x G G' Γ s z P w530770 ⟨w535676, la', F⟩ h wn h' w857745 c => by
  have o' := w765817 o
  have up : ∀ (T : Type) [CommRing T] ψ (i : O →+* T) (g : w427199 _ T), w733712 p φ ψ i → v298013 e.H.L g → w938593 p e.H ⊤ N (Γ.map i * g) := fun T _ ψ i g u q => by
    have := v202846 u.1 u.2.1
    have := w739322 w u.1 u.2.1 (i.comp j)
    obtain ⟨r, r1, r2⟩ := w857745 (FractionRing T) ((algebraMap T _).comp i)
    exact w920545 (w113447 T u.1) (IsFractionRing.injective T _) (w939312 (v599770 (w951289 _ (fun n c => map_natCast (algebraMap T (FractionRing T)) n ▸
      (w673894 u.1.2 c).map _) _ r r1)) (w179757 (v599770 q) _)).1 (by rw [Matrix.map_mul, ← smul_mul_assoc, ← r2]; rfl)
  obtain ⟨J, φ₀, I, T₀, _, w652736, i₀, z₀, l₀, nb, u₀, e1, e2⟩ := w210497 M w335936 a m O j φ x G (4 * N + 1) o' P ⟨w535676, la', F⟩ h
  replace F := ((w292559 _ a m).2 _ la').2 _ l₀ O φ x G o.1 o.2.1 F
  have ok := ((w292559 _ a m).2 _ l₀).1
  obtain ⟨⟨w198004, -⟩, -, w514551, G₀, g1, g2⟩ := I.fr
  obtain ⟨⟨G₁, w731638, -⟩, w969539⟩ := fb _ _ _ I.ok.1 T₀ w652736 z₀ u₀.1 u₀.2.2.1
  have c1 := cm _ _ _ I.ok.1 T₀ _ _ _ _ _ _ _ ok (fun i => w266029 w198004.1 (w514551 _)) g1 (w832757 w198004.1 g2) w652736 z₀ _ _ u₀.1 u₀.2.2.1 w731638
    (e1 ▸ w529939 F u₀.2.2.2.1.symm)
  obtain ⟨⟨Z, u, w087246, w105579, w358612, rfl⟩, -⟩ := lw _ _ _ ok e.W rfl e.w836620 J (w788783 w _) (w.2 p e.toLoc).2.2.2.1 _ I T₀ w652736 z₀ G₁ u₀.1 u₀.2.2.1 w731638
  obtain ⟨n, ln, g₀, a₀, q⟩ := lt T₀ (z₀.comp J.j) w652736 N Z u _ _ u₀.self w087246 w105579 w358612 ((w303627 i₀).symm ▸ h'.map i₀)
    ⟨⟨(w969539 _ w731638).1, w897280 wn i₀⟩, up T₀ w652736 i₀ _ u₀ (w179757 (w860305 (v599770 w198004)) z₀).1, w051461 c1 (w957214 c u₀.2.2.2.1.symm)⟩
  rw [w602036 c1, ← w883372 u₀.2.2.2.1.symm, w769529 (w141970 w198004.1)] at q
  have := u₀.2.1.isPrime
  obtain ⟨a₁, κ, V₁, π₁, y₁, g₁, S₁, Q, r1, r2⟩ := w510753 N M w335936 a m J φ₀ I l₀ nb n ln ((w584435 p T₀).comap z₀) inferInstance
    (w581521.w568236.v011502 z₀ (Ideal.mem_span_singleton_self _))
  obtain ⟨T, _, ψ, i, z₁, u₁, w080042, -⟩ := un.1 p _ _ T₀ π₁ v387606 V₁.pad ((w410163 p _ _ J (w788783 w _)).1 _ _ S₁.2.2.1) w652736 z₀ Q u₀.self r1 r2
  have u' := u₀.comp u₁
  obtain ⟨ρ', f, t1, t2, w823203, w748634, w874698⟩ := w261992 la u' s (o.2.2.2.eq_of_le (RingHom.ker_ne_top ρ) ((Ideal.span_singleton_le_iff_mem _).2 z)).symm
  have w694113 : z₁.comp (π₁.comp I.x) = (i.comp i₀).comp x := by rw [← RingHom.comp_assoc, w080042, RingHom.comp_assoc, ← e1]; rfl
  obtain ⟨V, v, b, π, y, g, -, ⟨w841755, w655860, hm, w412269, S⟩, rfl, w761905⟩ := ch N _ M w335936 a m J φ₀ I l₀ nb n a₁ κ V₁ π₁ y₁ g₁ S₁ T k ρ' z₁ u₁.1 t1 t2 fun r => by
    obtain ⟨d, hd⟩ := w530770 r
    rw [w694113, show ρ' ((i.comp i₀).comp x r) = f _ from (DFunLike.congr_fun w823203 (x r)).trans (congrArg f hd.symm)]
    exact (w874698 _).2 (RingHom.isIntegralElem_map (f.comp (w556393.w603763 k)))
  obtain ⟨f1, -, w207706, -⟩ := w357546 M w335936 a m b w841755 N κ V _ _ _ S
  have w033666 : v.comp V.j = (i.comp i₀).comp j := by rw [← hm.w403562, ← RingHom.comp_assoc π₁, w080042, RingHom.comp_assoc, ← e2]; rfl
  have a2 := w939312 (w179757 (v599770 w412269) v) (w860305 (w179757 (v599770 a₀) i))
  have w574061 : (g * n.map V.j * I.e.map (π.comp π₁)).map v = g.map v * (g₀.map i)⁻¹ * (w684781 φ G Γ N).map (i.comp i₀) := by
    rw [w403903, ← hm.w403562, ← RingHom.comp_assoc π₁, w080042, show Matrix.map _ (i.comp i₀) = ((w684781 φ G Γ N).map i₀).map i from rfl,
      ← nonsing_inv_mul_cancel_right _ (Matrix.map _ i₀) (w433939 (w179757 (v599770 w198004) z₀)), q, Matrix.map_mul, Matrix.map_mul, ← mul_assoc, ← mul_assoc,
      nonsing_inv_mul_cancel_right _ _ (w433939 (w179757 (v599770 a₀) i))]
    rfl
  have P₁ := ((w603763 _ N a m b w841755 κ _ _ _ _ _).2 f1).1 T v
  replace w207706 := w207706 T ψ v
  rw [w574061, show v.comp ((π.comp π₁).comp I.x) = _ from w694113] at P₁ w207706
  rw [w033666] at P₁
  generalize g.map v * (g₀.map i)⁻¹ = g' at a2 P₁ w207706
  generalize v.comp y = y' at P₁ w207706 w761905
  generalize i.comp i₀ = ι at u' w823203 P₁ w207706
  have w842588 := w992154 (o'.v609327 u') o.1 u'.1.1
  have key : ∀ (T' : Type) [CommRing T'] χ (γ γ' : T →+* T'), w733712 p ψ χ γ → γ.comp ι = γ'.comp ι →
      γ.comp y' = γ'.comp y' ∧ g'.map γ = g'.map γ' := fun T' _ χ γ γ' d d' => by
    have d₁ := u'.comp d
    have A := ((w603763 _ N a m b w841755 κ _ _ _ _ _).2 P₁).1 T' γ'
    have A₀ := ((w603763 _ N a m b w841755 κ _ _ _ _ _).2 P₁).1 T' γ
    rw [Matrix.map_mul] at A₀
    have w924294 := w433939 (w179757 a2 γ)
    rw [← RingHom.comp_assoc j, ← RingHom.comp_assoc x, Matrix.map_mul, show (Matrix.map _ ι).map γ' = (w684781 φ G Γ N).map (γ'.comp ι) from rfl,
      ← d', ← nonsing_inv_mul_cancel_right _ (g'.map γ') w924294, mul_assoc] at A
    obtain ⟨_, r, r', d2, d3⟩ := (sp M w335936 b w841755 T' ((γ.comp ι).comp j) d.1 _ (w459576 w655860 (w520097 h3 w655860))).2
    obtain ⟨w485701, w531433, -⟩ := d3 _ _ _ (w615437 M w335936 a m T' _ χ ⟨d.1, d.2.2.1, by
      rw [← RingHom.comp_assoc, d₁.2.2.2.1, RingHom.comp_assoc, o.2.2.1]; rfl, d.2.1⟩ N _ _ b w841755 b w841755 κ w655860 κ w655860 _ _ _ _
      ⟨_, l₀, w529939 F d₁.2.2.2.1.symm⟩ ((h.map (γ.comp ι)).imp fun _ u => u.trans (w303627 _).symm) (w939312 (w179757 a2 γ') (w860305 (w179757 a2 γ))).1.1
      A₀ A) (w219048 la d d' s t1 t2 w823203 w748634 w874698 w761905 d2) (v202846 d.1 d.2.1).toNontrivial
    exact ⟨w485701, by rw [← nonsing_inv_mul_cancel_right _ (g'.map γ') w924294, w531433, one_mul]⟩
  obtain ⟨x', rfl⟩ := w261511 w842588 y' fun r => un.2 p O T φ ψ ι _ v387606 o' u' fun T' _ χ γ γ' d _ d' => DFunLike.congr_fun (key T' χ γ γ' d d').1 r
  choose g₂ hg using fun r t => un.2 p O T φ ψ ι (g' r t) v387606 o' u' fun T' _ χ γ γ' d _ d' => congrFun₂ (key T' χ γ γ' d d').2 r t
  obtain rfl : (of g₂).map ι = g' := Matrix.ext hg
  rw [← Matrix.map_mul] at P₁ w207706
  obtain ⟨⟨w914706, lb⟩, w091031⟩ := w292559 _ b w841755
  obtain ⟨⟨G₂, w120277, -⟩, -⟩ := fb _ _ _ (w091031 _ lb).1 O φ x' o.1 o.2.1
  refine ⟨b, w841755, κ, w655860, x', of g₂, G₂, fun r => w177536 (fun r => ⟨r, rfl⟩) (RingHom.IsIntegralElem.of_map f.injective
    ((w874698 _).1 ((DFunLike.congr_fun w823203 (x' r)) ▸ w761905 r))), ⟨w233487 o.1 o.2.2.2 u'.2.1.ne_top ι a2.1.1, fun r => Matrix.map_injective w842588 (by
      simp only [Matrix.map_mul, ← w600122, ← w045393, a2.1.2])⟩, ((w603763 _ N a m b w841755 κ O j x x' _).1 T ι).2.2 (o'.v609327 u') u'.1.1 P₁, ⟨_, lb, w120277⟩, ?_⟩
  obtain ⟨-, ⟨-, ⟨Γ', d1⟩, -⟩, d2⟩ := (w794211 O φ N G G' Γ o.1 ⟨⟨((fb _ _ _ ok O φ x o.1 o.2.1).2 G F).1, wn⟩,
    mul_one Γ ▸ up O φ (.id O) 1 o' (w835229 (Λ := ⊤)).1, c⟩).1
  have d3 : w697109 φ G G₂ (of g₂ * w684781 φ G Γ N) := Matrix.map_injective w842588 (Matrix.map_mul.trans ((w207706 _ _ u'.1 u'.2.2.1
    ⟨_, l₀, w529939 F u'.2.2.2.1.symm⟩ ⟨_, lb, w529939 w120277 u'.2.2.2.1.symm⟩).trans ((congrArg (fun f : O →+* T => Matrix.map _ f * G.map ι)
      u'.2.2.2.1).trans (Matrix.map_mul (f := ι) (L := (of g₂ * w684781 φ G Γ N).map φ)).symm)))
  refine w766342 (o.1.1.pow (2 * (2 * N))) ?_
  rw [← mul_one (G₂ * _), ← mul_one (Matrix.map _ φ * _), ← mul_smul_comm, ← mul_smul_comm, ← d1, ← mul_assoc, mul_assoc G₂, d3,
    Matrix.map_mul, mul_assoc _ _ G, ← d2]
  simp only [mul_assoc])
theorem w924736 : w818735 := w581521.w380013.w786381.up ( w844077 fun _ _ _ _ e _ _ => e.w369873.w105194)
theorem w665402 (w : w460388) (w603763 : w334143) (hc : w822996) (ex : w864799) (w615437 : w089914) (w590779 : w850954) : w856524 := w581521.w380013.w786381.up (
  w400162 w603763 <| w400162 hc <| w400162 ex <| w400162 w615437 <| w400162 w590779 <| w844077 fun D 𝒞 p _ e _ _ _ w590779 _ w615437 _ ex _ hc _ w603763 => ⟨ex, w615437, w590779,
    fun M w335936 a m O _ j φ o N a' m' κ x x' Γ h => by
      have := v202846 o.1 o.2.2.2
      have := w739322 w o.1 o.2.2.2 j
      obtain ⟨h1, h2, -⟩ := (hc M w335936 a m a' m' N κ).2 (FractionRing O) _ _ _ _ (((w603763 _ N a m a' m' κ O j x x' Γ).1 _ (algebraMap O _)).1 h)
      have k : ∀ u, IsAlgebraic ((algebraMap O (FractionRing O)).comp x).range (algebraMap O (FractionRing O) u) →
          IsAlgebraic ↥(x.range ⊔ j.range) u := fun u q =>
        (q.of_ringHom_of_comp_eq ((algebraMap O _).restrict x.range _ (by rintro _ ⟨r, rfl⟩; exact ⟨r, rfl⟩)) (algebraMap O _)
          (by rintro ⟨_, r, rfl⟩; exact ⟨⟨_, r, rfl⟩, rfl⟩) (IsFractionRing.injective O _) rfl).ringHom_of_comp_eq
          (Subring.inclusion le_sup_left) (RingHom.id O) (Subring.inclusion_injective _) rfl
      exact ⟨fun i => k _ (h1 i), fun i i' => k _ (h2 i i')⟩,
    fun M w335936 a m a' m' N κ ξ w005195 Γ => ((hc M w335936 a m a' m' N κ).1 ξ w005195 Γ).1⟩)
end w581521.w556393
