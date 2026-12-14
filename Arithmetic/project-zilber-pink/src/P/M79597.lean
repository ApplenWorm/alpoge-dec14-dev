import P.M13139
import P.M63304

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace w175273
open w581521 w581521.L w175273.L w892357 w810138.F w014075 MvPolynomial Module Matrix
open w810138 (w478944)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem _root_.w740358.w981778 {w568087 : ℕ} (lb : w740358.w084172 w568087) (a : w481439) (x₀ : w037870) (y₀ : w281848) (w318025 : w262357) (w749342 : w432984) (l1 : w436873) (w544947 : w918717) (sg : w511574) (w097175 : w740358.w282578 w568087) (w633310 : w823841) (rel : w740358.w954978 w568087)
    (w579066 : w740358.w176406 w568087) (al : w740358.w809032 w568087) : w740358.w282450 w568087 := by
  intro S g
  refine w056784.w054713.mono (w056784.w054713.v873474 (w056784.w054713.v873474 (al g) (w579066 g)) (w056784.w054713.v873474 (w097175 g) (w056784.w054713.v873474 (rel g) (lb.w248965 g)))) ?_
  rintro M M0 ⟨⟨al, w579066⟩, w097175, rel, mu⟩ h3 f b l x₁ n₁ u
  have bs := fun D => ((S.C D).base M M0 h3).1
  have L := (l1 g b.r b.B).2
  obtain ⟨𝔭, p1, p2⟩ := (a.l.w556812 g b.r).2.1
  have w564880 : ∀ T, w228282.w496948 l.1 T ↔ w228282.w668408 (𝔭 ⊓ l.1.normalizer) T := fun T => ⟨fun h => (p2 T h.1).1.w682124 a.l h, fun h =>
    (((a.l.w556812 g b.r).2.2 T h.1).2.2.2.1 _ n₁.1.2.1).2 ((h.w731507 a.l).trans inf_le_right)⟩
  obtain ⟨w271382, w200115, -, s, -⟩ := a.l.w862524 g b.r _ l.1 b.𝔲 _ ((w564880 _).1 n₁.1) (le_inf (fun A h => (p1 A).2 (n₁.1.2.1 A h)) l.1.le_normalizer) inf_le_right u
  have u₁ := le_inf_iff.1 s.le.2.2.2
  obtain ⟨w056375⟩ := mu b.r w200115 (w228282.w986300 a.l u₁.2 n₁.1.2.1)
  obtain ⟨t₀, ht⟩ := y₀.w421220 b.B.E
  obtain ⟨N, hN⟩ := (x₀.w924829 _ _ _ n₁.2).1
  obtain ⟨v, w573381⟩ := ((x₀.w924829 _ _ _ n₁.2).2.1 N).1 hN
  obtain ⟨E', e', h⟩ := y₀.pd b.B.w878712 b.B.E
  obtain ⟨E₂, e₂, h₂⟩ := y₀.pd b.B.E E'
  have ex : ∀ x, w496948 l x → ∃ x', w812906 l w271382 (v *ᵥ t₀) x x' := fun x n =>
    let ⟨T', a1, a2, _⟩ := s.ex _ ((w564880 _).1 n.1)
    let ⟨y', w747348, w583709⟩ := y₀.t1 _ t₀ _ _ N v ht n.2 w573381
    ⟨(T', y'), n, a1, a2, w747348, w583709⟩
  have w871141 : ∀ x, w496948 l x → w457948 l x = w457948 l x₁ := fun x n => by
    obtain ⟨x', w⟩ := ex x n
    obtain ⟨x'', w'⟩ := ex x₁ n₁
    have e2 := (a.l.w536013 g b.r _ _ _ b.𝔲 _ _ _ s u ((w564880 _).1 n.1) w.2.1 w.2.2.1).2.1
    have w033666 := (a.l.w536013 g b.r _ _ _ b.𝔲 _ _ _ s u ((w564880 _).1 n₁.1) w'.2.1 w'.2.2.1).2.1
    have w574061 := ((w564880 _).1 n.1).w796677 a.l ((w564880 _).1 n₁.1)
    have w727708 := w.2.2.1.w796677 a.l w'.2.2.1
    obtain ⟨c1, c2, -⟩ := w015639 (B := b.B) a w318025 n.1
    obtain ⟨d1, d2, -⟩ := w015639 (B := b.B) a w318025 n₁.1
    have w915672 := w098722 c1 d1.1
    have w905775 := w098722 d1 c1.1
    have w383179 := w098722 (w997254 a w318025 n).1 n₁.2.1
    have w550517 := w098722 (w997254 a w318025 n₁).1 n.2.1
    rw [w175273.L.w796677 a n.1.2.1, w175273.L.w796677 a n.1.2.1]; omega
  let b' : w529675 g M := ⟨b.r, w200115, w056375, b.B.up h⟩
  let R := fun (p : b.B.P b.r) (p' : (b.B.up h).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up h).X b.r ∧
    ∃ x ∈ w059429 M {p}, ∃ x' ∈ w059429 (B := b.B.up h) M {p'}, w812906 l w271382 (v *ᵥ t₀) x x'
  have cl : v556251 (b.B.X b.r ×ˢ (b.B.up h).X b.r) (w704162 (fun x (i : _ × _) => b.θ S x.1 i.1 * b'.θ S x.2 i.2) w340002) {p | R p.1 p.2} := by
    obtain ⟨𝔥, w707706⟩ := (a.l.w055765 g b.r g b.r).2.2.2 (𝔭 ⊓ l.1.normalizer) l.1 w271382 (fun A h => (p1 A).1 h.1) s.le.1 s.le.2.1 s.le.2.2.1
    obtain ⟨G, g1, g2⟩ := w920559 (f' := (e₂ ∘ .inr) ∘ (e' ∘ .inr)) (w578466 h₂)
      (fun K _ c d => by rw [← Function.comp_assoc, w075962 h₂, w075962 h]; rfl) n₁.2.2.1 (v *ᵥ t₀)
    have := rel h3 b.r _ _ b.𝒟 w056375 b.B (b.B.up h) E₂ e₂ 𝔥 G _ _ _ _ _ _ w340002 h₂ (bs _) (bs _) le_rfl (fun y => w633310 _ _ M y M0 h3)
      (fun y => w633310 _ _ M y M0 h3) fun Y hY => by
        obtain ⟨T, T', e, a1, a2, a3⟩ := (w707706 Y).1 hY
        refine ⟨T, T', e, fun Z z Z' z' => (w707706 _).2 ⟨Z, Z', rfl, a1.w784722.1 (w228282.w208748 (u.trans s.le.1) _ z),
          a2.w784722.1 (w228282.w208748 u₁.1 _ z'), z'.1, ?_⟩⟩
        simpa using sub_mem (add_mem (w228282.w819045 u₁.2 z'.2) a3.2) (w228282.w819045 u z.2)
    have w731930 : ∀ z z', v033979 b.B (b.B.up h) e₂ 𝔥 G z z' ↔ w812906 l w271382 (v *ᵥ t₀) z z' := fun z z' => by
      have w087246 : w234091.v780494 e₂ (b.B.v687841 z) ((b.B.up h).v687841 z') ∘ (e₂ ∘ .inl) = b.B.v687841 z := funext fun i => w556606 i
      have w105579 : w234091.v780494 e₂ (b.B.v687841 z) ((b.B.up h).v687841 z') ∘ ((e₂ ∘ .inr) ∘ (e' ∘ .inr)) = z'.2 := funext fun i => (w682564 _).trans (w682564 i)
      have w358612 := g2 (w234091.v780494 e₂ (b.B.v687841 z) ((b.B.up h).v687841 z'))
      rw [w087246, w105579] at w358612
      refine ⟨fun ⟨c1, c2, _, w915672⟩ => ?_, fun w => ⟨(w707706 _).2 ⟨_, _, rfl, (w564880 _).1 w.1.1, w.2.2.1, w.2.1⟩,
        (h₂.2.1 _ _).2 ⟨w.1.2.1, w105584 (B := b.B.up h) ⟨w.2.1.1, w.2.2.2.1.1⟩⟩, g1, w358612.2 ⟨w.1.2.2.2, w.2.2.2.1.2, w.2.2.2.2.2⟩⟩⟩
      obtain ⟨T, T', e, a1, a2, a3⟩ := (w707706 _).1 c1
      obtain ⟨rfl, rfl⟩ := w857999 e
      obtain ⟨m1, w066881⟩ := (h₂.2.1 _ _).1 c2
      obtain ⟨d1, d2, d3⟩ := w358612.1 w915672
      exact ⟨⟨(w564880 _).2 a1, m1, n₁.2.2.1, d1⟩, a3, a2, ⟨((h.2.1 _ _).1 w066881).2, d2⟩, (w573381.2 t₀).1, d3⟩
    simp only [w731930] at this
    convert this using 1
    exact Set.ext fun p => and_assoc.symm
  have w995636 := ((sg _ _ _ _ _ _ _ _ _ _ (f b).model (f b').model).2 w340002 _ fun p q => ⟨q.1, q.2.1⟩).1 cl
  have ad := fun (b : w529675 g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have w652000 : ∀ (b : w529675 g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ w059429 M {p}, x ∈ b.B.X b.r ∧ (f b).v657442.sd p + finrank ℚ b.𝔲 = w457948 (w240665 b.𝔲 x) x := by
    rintro b p hp _ ⟨γ, c, δ, d, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    obtain ⟨t1, -, t2⟩ := w031880 w749342 l1 b.𝒟.symm (w228282.w822929 a.l c) (w912113 x₀.lv _ h3 d) hp
    exact ⟨t1, (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _) _ p (((l1 g b.r b.B).2 _ p).1 (ad b p hp)).1 le_sup_right).2.trans t2.symm⟩
  have m768693 : ∀ p ∈ b.B.X b.r, ∀ p' ∈ (b.B.up h).X b.r, ∀ x ∈ w059429 M {p}, ∀ x' ∈ w059429 (B := b.B.up h) M {p'}, w812906 l w271382 (v *ᵥ t₀) x x' →
      (f b').v657442.sd p' + w457948 (l ⊓ w240665 b.𝔲 x) x = (f b).v657442.sd p + finrank ℚ b.𝔲 := fun p hp p' hp' x c x' d w => by
    have w223984 := (w544947 g b.r b.B _ _ h l _ _ b.𝔲 _ _ x x' s u ((w564880 _).1 w.1.1) w).1
    have y2 := (w652000 b p hp x c).2
    have w501625 : (f b').v657442.sd p' + finrank ℚ w200115 = w457948 (w240665 w200115 x') x' := (w652000 b' p' hp' x' d).2
    omega
  have w573261 : finrank ℚ b.𝔲 ≤ w457948 l x₁ := by
    obtain ⟨-, c1, c2, -⟩ := (l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x₁ (((L l x₁).2 n₁).2.1 ((L l x₁).2 n₁).1)
    have := (((L l x₁).2 n₁).2.2.2 _ c1).2.2.1
    rwa [inf_eq_right.2 (show (w228282.v482476 g b.𝔲, ⊥) ≤ l from ⟨u, bot_le⟩), c2] at this
  refine ⟨_, w271382, w200115, w056375, _, E', e', h, s, fun x n => ⟨(w564880 _).1 n.1, w871141 x n, ex x n⟩,
    ⟨R, w457948 l x₁ - finrank ℚ b.𝔲, fun p p' r => ⟨r.1, r.2.1, ?_, ?_, ?_⟩, w995636⟩, Nat.sub_add_cancel w573261,
    fun p hp p' hp' => ⟨fun r => r.2.2, fun r => ⟨hp, hp', r⟩⟩⟩
  · intro c₀ c
    obtain ⟨t₁, -, t2, w823203⟩ := w682751 (S := (f b).v657442) (S' := (f b').v657442) (R := R) w995636
    have sep := (w097175 b.r w200115 w056375 h3 (b.B.up h) _ _ _ (bs _)).2
    choose! φ hφ using ex
    refine (a.G.f.w948529 _ (w171307 _)).2.1 _ ((Set.countable_range fun q : w810138.w467740 (g + b.r) × w473129 b.B.D.n =>
      b'.θ S (φ (v481252 q.1 q.2 p)) c / b'.θ S (φ (v481252 q.1 q.2 p)) c₀).mono ?_)
    rintro _ ⟨σ, hσ, rfl⟩
    have hq : ∀ z ∈ w340002, σ z = z := fun z q => hσ z (le_sup_left (a := w340002) q)
    obtain ⟨p₁, c1, -⟩ := (f b').spec.w670872 σ (hq _ (w228282.w556295.2 (f b').alg)) p' r.2.1
    obtain ⟨k, hk⟩ := Function.ne_iff.1 ((f b).model.ne p r.1)
    have w450000 : σ (b.θ S p k) ≠ 0 := (map_ne_zero σ).2 hk
    obtain ⟨-, -, _, ⟨γ, -, δ, -, p₀, e, rfl⟩, x', d, w⟩ := w823203 σ (fun z q => hq z (t2 q)) p p' p p₁ r ⟨r.1, r.1, b.θ S p k / σ (b.θ S p k),
      div_ne_zero hk w450000, funext fun i => by
        have : σ (b.θ S p i / b.θ S p k) = b.θ S p i / b.θ S p k := hσ _ (le_sup_right (a := w340002) (Subfield.subset_closure ⟨k, i, rfl⟩))
        rw [map_div₀, div_eq_div_iff w450000 hk] at this
        show b.θ S p i = b.θ S p k / σ (b.θ S p k) * σ (b.θ S p i)
        rw [div_mul_eq_mul_div, eq_div_iff w450000, ← this, mul_comm]⟩ c1
    rw [show p₀ = p from e] at w
    have w' := hφ _ w.1
    have w295574 : x' ∈ (b.B.up h).X b.r := ⟨w.2.1.1, w.2.2.2.1.1⟩
    obtain ⟨p₂, e₂', o, -⟩ := w568053 a (Set.singleton_subset_iff.2 c1.2.1) d
    rw [show p₂ = p₁ from e₂'] at o
    have nu := ((l1 g b.r (b.B.up h)).1 w200115 w056375.symm x' w295574).2.1
    have w617143 := (sep x' w295574 p₁ c1.2.1).2 (w253176 (Set.singleton_subset_iff.2 (((l1 g b.r _).2 _ _).2 nu).1) o)
    have w909964 := (a.l.w536013 g b.r _ _ _ b.𝔲 _ _ _ s u ((w564880 _).1 w.1.1) w.2.1 w.2.2.1).2.2.le ⟨w'.2.1, w.2.2.1.w784722.2 w'.2.2.1⟩
    have e2 := (w544947 g b.r b.B _ _ h l _ _ b.𝔲 _ _ _ x' s u ((w564880 _).1 w.1.1) w).2.2 _ w'
    have e1 := (w015639 (B := b.B.up h) a w318025 nu.1).2.2 _ w909964
    have w020316 := (sep x' w295574 _ ⟨w'.2.1.1, w'.2.2.2.1.1⟩).2 (w884074 ⟨w909964, by
      have w277002 : v504839 (b.B.up h) (w228282.v482476 g w200115) ≤ ⊥ := fun c hc => b.B.w979631.1 (((LieSubalgebra.mem_bot _).1
        (w677354 a (w868578 ((w117698 a nu.1.2.1).1.trans w369974.le) hc))).trans (map_zero _).symm)
      have w694113 := sub_eq_zero.1 (w058938.le (w156905.2 w277002 e1.2))
      rw [show (b.B.up h).v687841 (φ _) = (b.B.up h).v687841 x' from congrArg₂ (w234091.v780494 e') w694113 e2]
      exact ⟨nu.2.1, by simp⟩⟩)
    refine ⟨(γ, δ), (w864450 w020316 w617143 c c₀).trans ?_⟩
    rw [map_div₀]
    exact w864450 c1.2.2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩ c c₀
  · obtain ⟨hp, hp', x, c, x', d, w⟩ := r
    have w223984 := m768693 p hp p' hp' x c x' d w
    have y2 := (((L l x).2 w.1).2.2.2 _ ((L _ x).1 (ad b x (w652000 b p hp x c).1)).1).2.2.1
    have w501625 := w871141 x w.1
    exact (by omega : ∀ s s' k u m m', s' + k = s + u → k ≤ m → m = m' → u ≤ m' → s ≤ s' + (m' - u)) _ _ _ _ _ _ w223984 y2 w501625 w573261
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 ((f b').model.ne p' r.2.1)
    have := w171307 (b'.θ S p')
    obtain ⟨K, K1, K2, w513889⟩ : ∃ K : Subfield ℂ, IsAlgClosed K ∧ w228282.w397363 w340002 (b'.θ S p') ≤ K ∧ ∀ t ∈ K, IsAlgebraic (w228282.w397363 w340002 (b'.θ S p')) t :=
      ⟨(algebraicClosure (w228282.w397363 w340002 (b'.θ S p')) ℂ).toSubfield, (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed,
        fun z q => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨z, q⟩ : w228282.w397363 w340002 (b'.θ S p'))), fun _ q => mem_algebraicClosure_iff.1 q⟩
    have n0 := (f b).model.ne p r.1
    have s0 := w653150 (S := (f b).v657442) (K := K) a.G r.1
    have w489474 : w340002 ≤ K := le_sup_left.trans K2
    have w343938 : ∀ w ∈ (f b).v657442.v714144 K p, R w p' := fun w hw => by
      obtain ⟨𝓕, f1, f2⟩ := cl
      refine (Set.ext_iff.1 f2 (w, p')).2 ⟨⟨hw.1, r.2.1⟩, fun F hF => ?_⟩
      have z := ((Set.ext_iff.1 f2 (p, p')).1 r).2 F hF
      obtain ⟨j, P, w087246, w105579, rfl⟩ := f1 hF
      have ev : ∀ w, eval (b.θ S w) (bind₁ (fun i => MvPolynomial.X i.1 * C (v343061 (b'.θ S) k p' i.2)) P) =
          (b'.θ S p' k)⁻¹ ^ j * eval (fun i => b.θ S w i.1 * b'.θ S p' i.2) P := fun w => by
        rw [w228282.w979088, ← w228282.w145791 w087246]
        congr 2; funext i; simp only [map_mul, eval_X, eval_C, v343061, Pi.smul_apply, smul_eq_mul]; ring
      have := hw.2 _ ⟨1 * j, _, w087246.aeval _ fun i => (isHomogeneous_X ℂ i.1).mul (isHomogeneous_C _ _),
        w228282.w890535 (fun m => w489474 (w105579 m)) _ fun i => (w228282.w701656 K _).mul (w228282.w172925 (K2 (le_sup_right (a := w340002)
          (Subfield.subset_closure ⟨k, i.2, rfl⟩)))), rfl⟩ ((ev p).trans (mul_eq_zero_of_right _ z))
      exact (mul_eq_zero.1 ((ev w).symm.trans this)).resolve_left (pow_ne_zero _ (inv_ne_zero hk))
    have w343271 := al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)
    have w511153 := (w579066 b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)).2
    have w118672 : ∀ x z x', w812906 l w271382 (v *ᵥ t₀) x x' → w812906 l w271382 (v *ᵥ t₀) z x' → z ∈ v460018 l x := fun x z x' c d =>
      ⟨⟨d.1.1.1, by simpa using sub_mem c.2.1.2 d.2.1.2⟩, d.1.2.1, by simpa using sub_mem c.2.2.2.1.2 d.2.2.2.1.2⟩
    obtain ⟨_, ⟨x', d, x, w, rfl⟩, w512847⟩ := w511153 _ {Z | ∃ x' ∈ w059429 (B := b.B.up h) M {p'}, ∃ x, w812906 l w271382 (v *ᵥ t₀) x x' ∧ Z = w059429 M (v460018 l x)} s0
      ((Set.countable_range fun q : w810138.w467740 (g + b.r) × w473129 b.B.E.n =>
        w059429 M {x | w812906 l w271382 (v *ᵥ t₀) x (v481252 (B := b.B.up h) q.1 q.2 p')}).mono (by
          rintro _ ⟨_, ⟨γ, -, δ, -, p₀, e, rfl⟩, x, w, rfl⟩
          rw [show p₀ = p' from e] at w
          exact ⟨(γ, δ), congrArg _ (Set.ext fun z => ⟨w118672 x z _ w, w.move l1⟩)⟩))
      (by rintro _ ⟨_, -, x, w, rfl⟩; exact (w343271 l x w.1 u).1.1) fun w hw => by
        obtain ⟨c1, -, x, c, x', d, q⟩ := w343938 w hw
        obtain ⟨w₀, e, o, -⟩ := w568053 a (Set.singleton_subset_iff.2 c1) c
        rw [show w₀ = w from e] at o
        exact ⟨_, ⟨x', d, x, q, rfl⟩, w253176 (Set.singleton_subset_iff.2 ((L l x).2 q.1).1) o⟩
    obtain ⟨z, w617143, w020316, -, w209388, w574720⟩ := v117186 a x₀.lv w749342 l1 b.𝒟.symm h3 (fun l x u v => (w343271 l x u v).1.1) (w318652 a.G (f b).v657442).empty w511153
      w.1 u r.1 s0 (w228282.w930791 _ _ r.1) w512847 (w228282.w540491 (w228282.w467120 w489474 (w187158 (S := (f b).v657442) a.G r.1)) ((f b).spec.least p r.1).1.2)
    have w223984 := m768693 p r.1 p' r.2.1 z w020316 x' d (w.move l1 w617143)
    have y2 := (w343271 _ z w209388 (le_inf u le_sup_right)).2
    have w501625 := mono (S := (f b).v657442) a.G w574720
    have w822701 := (w368709 (S := (f b).v657442) (K := K) a.G a.k r.1).trans (((a.k.hRK _ _ _ _ _ n0 n0).2.2.2 K K2).2 w513889)
    exact (by omega : ∀ s s' k u d o e, s' + k = s + u → d + u = k → o ≤ d → o = e → s' + e ≤ s) _ _ _ _ _ _ _ w223984 y2 w501625 w822701
end w175273
end
