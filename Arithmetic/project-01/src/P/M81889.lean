module
public import P.M53833
public import P.M77988
public import P.M47138
public import P.M10661
public import P.M58407
public import P.M91192

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494.w905897
open Dual IsLocalRing
open scoped NNReal

section w200342
variable {Φ : Type} [Field Φ] (w : Valuation Φ ℝ≥0)

private theorem w964617 {x : Φ} (h : w x ≤ 1) : w915798 w x = residue w.valuationSubring ⟨x, h⟩ := dif_pos h

private theorem w996672 {x : Φ} (h : ¬w x ≤ 1) : w915798 w x = 0 := dif_neg h

private theorem w862851 {x : Φ} (h : w x ≤ 1) : w915798 w x = 0 ↔ w x < 1 := by
  rw [w964617 w h, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private theorem w466770 : w915798 w 0 = 0 := (w862851 w (by simp)).2 (by simp)

private theorem w434179 : w915798 w 1 = 1 := by
  rw [w964617 w (by simp)]
  exact map_one (residue w.valuationSubring)

private theorem w484795 {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w915798 w (x + y) = w915798 w x + w915798 w y := by
  rw [w964617 w hx, w964617 w hy, w964617 w ((w.map_add x y).trans (max_le hx hy))]
  exact map_add (residue w.valuationSubring) ⟨x, hx⟩ ⟨y, hy⟩

private theorem w307955 {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w915798 w (x * y) = w915798 w x * w915798 w y := by
  rw [w964617 w hx, w964617 w hy, w964617 w ((w.map_mul x y).trans_le (mul_le_one' hx hy))]
  exact map_mul (residue w.valuationSubring) ⟨x, hx⟩ ⟨y, hy⟩

private theorem w370020 {x : Φ} (hx : w x ≤ 1) : w915798 w (-x) = -w915798 w x := by
  rw [w964617 w hx, w964617 w (by rwa [Valuation.map_neg])]
  exact map_neg (residue w.valuationSubring) ⟨x, hx⟩

private theorem w036910 {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    w915798 w x = w915798 w y ↔ w (x - y) < 1 := by
  have hxy : w (x - y) ≤ 1 := (w.map_sub x y).trans (max_le hx hy)
  rw [← w862851 w hxy, sub_eq_add_neg, w484795 w hx (by rwa [Valuation.map_neg]), w370020 w hy,
    ← sub_eq_add_neg, sub_eq_zero]

private theorem w012155 {S : Set Φ} {x : Φ} (hx : x ∈ S) : w915798 w x ∈ w741080 w S := by
  by_cases h : w x ≤ 1
  · exact Subfield.subset_closure ⟨x, ⟨hx, h⟩, rfl⟩
  · rw [w996672 w h]
    exact zero_mem _

end w200342

section Map
variable {F Φ : Type} [Field F] [Field Φ] (v : Valuation F ℝ≥0) (w : Valuation Φ ℝ≥0) (l : F →+* Φ)
  (hl : ∀ x, w (l x) = v x)

def w145770 : v.valuationSubring →+* w.valuationSubring where
  toFun x := ⟨l x.1, show w (l x.1) ≤ 1 by rw [hl]; exact x.2⟩
  map_one' := Subtype.ext (map_one l)
  map_mul' x y := Subtype.ext (map_mul l x.1 y.1)
  map_zero' := Subtype.ext (map_zero l)
  map_add' x y := Subtype.ext (map_add l x.1 y.1)

instance : IsLocalHom (w145770 v w l hl) := ⟨fun x hx => by
  by_contra h
  have h1 : x ∈ maximalIdeal v.valuationSubring := (mem_maximalIdeal x).2 h
  rw [Valuation.mem_maximalIdeal_iff] at h1
  have h2 : w145770 v w l hl x ∈ maximalIdeal w.valuationSubring := by
    rw [Valuation.mem_maximalIdeal_iff]
    show w (l x.1) < 1
    rw [hl]
    exact h1
  exact (mem_maximalIdeal _).1 h2 hx⟩

def w763993 : ResidueField v.valuationSubring →+* ResidueField w.valuationSubring :=
  ResidueField.map (w145770 v w l hl)

private theorem w371558 (x : F) : w763993 v w l hl (w915798 v x) = w915798 w (l x) := by
  by_cases h : v x ≤ 1
  · rw [w964617 v h, w964617 w (show w (l x) ≤ 1 by rw [hl]; exact h), w763993,
      ResidueField.map_residue]
    rfl
  · rw [w996672 v h, w996672 w (by rwa [hl]), map_zero]

end Map

theorem w606333 (w003287 : w814393) : w130149 := by
  intro facts hPL hFG w204204 w736285 w963781 hLP F Φ _ _ _ _ a b c s w g hab hw w559697 w827297 w440456 w581550
  classical
  obtain ⟨w255866, w553500⟩ := w827297
  obtain ⟨w268332, w236722⟩ := w440456
  have w844427 : ∀ j, w (a (w255866 j)) ≤ 1 := fun j => w553500.frame.mem j
  have w706041 : ∀ j, w (c (w268332 j)) ≤ 1 := fun j => w236722.frame.mem j
  set K := w741080 w (Set.range (b : F →+* Φ)) with hK
  have hind : AlgebraicIndependent K (w915798 w ∘ a ∘ w255866) :=
    (w681010 F Φ b w g (a ∘ w255866) w844427).mp ((w204204 F F Φ a b s w hw w559697).2.1 g w255866 w553500.w290733)
  have w578199 : ¬AlgebraicIndependent K (w915798 w ∘ c ∘ w268332) := fun h =>
    w581550 (hFG F F Φ c b s w hw g w268332 ⟨w268332, w236722⟩ ((w681010 F Φ b w g (c ∘ w268332) w706041).mpr h))
  obtain ⟨κ', i, w558183, w038174, hclosed, w592256⟩ := w176992 _ K g _ _ hind w578199
  have w388728 : ∀ f, w (c f) ≤ 1 → w915798 w (c f) ∈ κ' := fun f hf =>
    hclosed _ (w229057 (Subfield.closure_le.mpr w038174) (w003287 F Φ c s w g w268332 w236722 f hf))
  obtain ⟨Ω, _, _, _, w₀, l, S, hw₀, hl, hres, hS⟩ :=
    w230121 facts.w677284 facts.w661326 Φ s w hw
  have hl' : ∀ x, w₀ (l x) = w x := fun x => DFunLike.congr_fun hl x
  set θ := w763993 w w₀ (l : Φ →+* Ω) hl' with w606571
  have hθ : ∀ x, θ (w915798 w x) = w915798 w₀ (l x) := w371558 w w₀ (l : Φ →+* Ω) hl'
  have hS1 : w₀ S ≤ 1 := by
    have h := hS (MvPolynomial.X 0)
    simp [MvPolynomial.support_X] at h
    exact h.le
  have w136572 : Transcendental (w741080 w₀ (Set.range (l : Φ →+* Ω))) (w915798 w₀ S) :=
    algebraicIndependent_unique_type_iff.mp
      ((w681010 Φ Ω l w₀ 1 ![S] (fun j => by rw [Subsingleton.elim j 0]; exact hS1)).mp hS)
  have w534937 : θ.fieldRange ≤ w741080 w₀ (Set.range (l : Φ →+* Ω)) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := residue_surjective z
    have hx : residue w.valuationSubring x = w915798 w x := (w964617 w x.2).symm
    rw [hx, hθ]
    exact w012155 w₀ ⟨(x : Φ), rfl⟩
  have w312725 : Transcendental θ.fieldRange (w915798 w₀ S) := fun h => w136572 (w229057 w534937 h)
  haveI := hres
  obtain ⟨ι, w379922, w062821⟩ := w076765 _ _ κ' (w915798 w (a (w255866 i))) θ (w915798 w₀ S) w592256 w312725
  have w875141 : ∀ x, w915798 w x ∈ κ' → ι (w915798 w x) = w915798 w₀ (l x) := fun x hx => by
    rw [w379922 _ hx, hθ]
  have w451495 : ∀ e, ι (w915798 w (b e)) = w915798 w₀ (l (b e)) := fun e =>
    w875141 _ (w558183 (w012155 w ⟨e, rfl⟩))
  let ιF : (w578634 w a).valuationSubring →+* ResidueField w₀.valuationSubring :=
    ι.comp ((residue w.valuationSubring).comp (w145770 (w578634 w a) w (a : F →+* Φ) fun _ => rfl))
  have w207513 : ∀ x : (w578634 w a).valuationSubring, w (a x) ≤ 1 := fun x => x.2
  have w621429 : ∀ x : (w578634 w a).valuationSubring, ιF x = ι (w915798 w (a x)) := fun x => by
    show ι (residue _ _) = _
    rw [w964617 w (w207513 x)]
    rfl
  obtain ⟨a', w720833, w690526⟩ := hLP F s (w578634 w a) g Ω w₀ ιF ⟨w255866, w553500⟩ hw₀
    (fun x => by rw [w621429, map_eq_zero_iff ι ι.injective]; exact w862851 w (w207513 x))
    (fun q h h' => by
      rw [w621429]
      show ι (w915798 w (a (algebraMap w687479 F q))) = _
      rw [a.commutes, ← b.commutes, w451495, b.commutes, l.commutes,
        w964617 w₀ (h' : w₀ (algebraMap w687479 Ω q) ≤ 1)])
  have w961699 : ∀ x, w₀ (a' x) = w (a x) := fun x => DFunLike.congr_fun w720833 x
  have w113095 : ∀ x, w (a x) ≤ 1 → w915798 w₀ (a' x) = ι (w915798 w (a x)) := fun x hx => by
    have hx' : w₀ (a' x) ≤ 1 := by rw [w961699]; exact hx
    rw [w964617 w₀ hx', ← w690526 x hx hx']
    exact w621429 ⟨x, hx⟩
  let lb : F →+* Ω := ((l.comp b : F →ₐ[w687479] Ω) : F →+* Ω)
  have w568234 : K ≤ (w741080 w₀ (Set.range lb)).comap ι := Subfield.closure_le.mpr (by
    rintro _ ⟨x, ⟨⟨e, rfl⟩, -⟩, rfl⟩
    show ι (w915798 w (b e)) ∈ w741080 w₀ (Set.range lb)
    rw [w451495]
    exact w012155 w₀ ⟨e, rfl⟩)
  have w836084 : w741080 w₀ (Set.range lb) ≤ K.map ι := Subfield.closure_le.mpr (by
    rintro _ ⟨y, ⟨⟨e, rfl⟩, -⟩, rfl⟩
    exact ⟨w915798 w (b e), w012155 w ⟨e, rfl⟩, w451495 e⟩)
  let w413455 : K →+* w741080 w₀ (Set.range lb) :=
    { toFun := fun k => ⟨ι k, w568234 k.2⟩, map_one' := Subtype.ext (map_one ι),
      map_mul' := fun x y => Subtype.ext (map_mul ι x.1 y.1), map_zero' := Subtype.ext (map_zero ι),
      map_add' := fun x y => Subtype.ext (map_add ι x.1 y.1) }
  have hfK : Function.Surjective w413455 := fun y => by
    obtain ⟨k, hk, w026327⟩ := w836084 y.2
    exact ⟨⟨k, hk⟩, Subtype.ext w026327⟩
  have w222448 : w915798 w₀ ∘ a' ∘ w255866 = ι ∘ (w915798 w ∘ a ∘ w255866) := funext fun j => w113095 _ (w844427 j)
  have w970037 : w204336 (l.comp b) w₀ (a' ∘ w255866) := by
    refine (w681010 F Ω lb w₀ g (a' ∘ w255866) (fun j => (w961699 _).trans_le (w844427 j))).mpr ?_
    rw [w222448]
    exact hind.ringHom_of_comp_eq w413455 ι hfK ι.injective (RingHom.ext fun _ => rfl)
  have w305663 : w392972 s g (w578634 w₀ a') := by rw [w720833]; exact ⟨w255866, w553500⟩
  have w921805 : v810589 s w₀ a' (l.comp b) := hFG F F Ω a' (l.comp b) s w₀ hw₀ g w255866 w305663 w970037
  have hdisj : v873174 a' (l.comp b) := (w204204 F F Ω a' (l.comp b) s w₀ hw₀ w921805).2.2 g w305663
  obtain ⟨l', hl'a, w339221⟩ := ((hPL F F).2 Ω a' (l.comp b)).2.2 Φ a b hab hdisj
  have hla : ∀ x, l' (a x) = a' x := fun x => DFunLike.congr_fun hl'a x
  have hlb : ∀ x, l' (b x) = l (b x) := fun x => DFunLike.congr_fun w339221 x
  have hw' : v767183 s (w578634 w₀ l') :=
    ⟨fun q => by show w₀ (l' _) = _; rw [l'.commutes]; exact hw₀.1 q, fun x => hw₀.2 (l' x)⟩
  have w891464 : v810589 s (w578634 w₀ l') a b := by
    intro n x hx e
    have h1 := w921805 n x (fun q => by rw [← hla]; exact hx q) e
    show w₀ (l' (∑ i, a (x i) * b (e i))) = Finset.univ.sup fun i => w₀ (l' (b (e i)))
    simp only [map_sum, map_mul, hla, hlb]
    exact h1
  have w774167 : w578634 w₀ l' = w := w963781 F F Φ a b s w hw g (w578634 w₀ l') hw' hab ⟨w255866, w553500⟩ w559697 w891464
    (Valuation.ext fun x => by show w₀ (l' (a x)) = w (a x); rw [hla]; exact w961699 x)
    (Valuation.ext fun x => by show w₀ (l' (b x)) = w (b x); rw [hlb]; exact hl' (b x))
  have w500870 : ∀ y, w₀ (l' y) = w y := fun y => DFunLike.congr_fun w774167 y
  obtain ⟨hfr, -⟩ := w736285 F F Φ a b s w hw g hab ⟨w255866, w553500⟩ w559697
  have hgen : ∀ y ∈ Subring.closure ((a : F → Φ) '' {x | w (a x) ≤ 1} ∪ (b : F → Φ) '' {x | w (b x) ≤ 1}),
      w y ≤ 1 ∧ w915798 w₀ (l' y) = ι (w915798 w y) := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem y hy =>
      rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact ⟨hx, by rw [hla]; exact w113095 x hx⟩
      · exact ⟨hx, by rw [hlb, w451495]⟩
    | zero => exact ⟨by simp, by rw [map_zero, w466770 w₀, w466770 w, map_zero]⟩
    | one => exact ⟨by simp, by rw [map_one, w434179 w₀, w434179 w, map_one]⟩
    | add y z _ _ hy hz =>
      exact ⟨(w.map_add y z).trans (max_le hy.1 hz.1), by
        rw [map_add, w484795 w₀ ((w500870 y).trans_le hy.1) ((w500870 z).trans_le hz.1), w484795 w hy.1 hz.1,
          map_add, hy.2, hz.2]⟩
    | neg y _ hy =>
      exact ⟨by rw [Valuation.map_neg]; exact hy.1, by
        rw [map_neg, w370020 w₀ ((w500870 y).trans_le hy.1), w370020 w hy.1, map_neg, hy.2]⟩
    | mul y z _ _ hy hz =>
      exact ⟨(w.map_mul y z).trans_le (mul_le_one' hy.1 hz.1), by
        rw [map_mul, w307955 w₀ ((w500870 y).trans_le hy.1) ((w500870 z).trans_le hz.1), w307955 w hy.1 hz.1,
          map_mul, hy.2, hz.2]⟩
  have hint : ∀ y, w y ≤ 1 → w915798 w₀ (l' y) = ι (w915798 w y) := by
    intro y hy
    obtain ⟨n, hn, d, hd, w110546, w590547⟩ := hfr y (Set.mem_univ y) hy
    have hn' := hgen n hn
    have hd' := hgen d hd
    have w994962 : ι (w915798 w d) ≠ 0 := by
      rw [Ne, map_eq_zero_iff ι ι.injective, w862851 w hd'.1, w110546]
      exact lt_irrefl 1
    have h1 : w915798 w₀ (l' y) * ι (w915798 w d) = ι (w915798 w y) * ι (w915798 w d) := by
      calc w915798 w₀ (l' y) * ι (w915798 w d) = w915798 w₀ (l' y) * w915798 w₀ (l' d) := by rw [hd'.2]
        _ = w915798 w₀ (l' (y * d)) := by
          rw [map_mul, w307955 w₀ ((w500870 y).trans_le hy) ((w500870 d).trans_le hd'.1)]
        _ = ι (w915798 w (y * d)) := by rw [w590547]; exact hn'.2
        _ = ι (w915798 w y) * ι (w915798 w d) := by rw [w307955 w hy hd'.1, map_mul]
    exact mul_right_cancel₀ w994962 h1
  have hcong : ∀ f, w (c f) ≤ 1 → w₀ (l' (c f) - l (c f)) < 1 := fun f hf => by
    rw [← w036910 w₀ ((w500870 _).trans_le hf) ((hl' _).trans_le hf), hint _ hf, w875141 _ (w388728 f hf)]
  refine ⟨Ω, inferInstance, inferInstance, w₀, l, l', hw₀, hl, w774167, w339221, hcong, w255866 i, ?_⟩
  refine (w681010 F Ω ((l.comp a : F →ₐ[w687479] Ω) : F →+* Ω) w₀ 1 ![l' (a (w255866 i))]
    (fun j => by rw [Subsingleton.elim j 0]; exact (w500870 _).trans_le (w844427 i))).mpr ?_
  refine algebraicIndependent_unique_type_iff.mpr ?_
  show Transcendental _ (w915798 w₀ (l' (a (w255866 i))))
  rw [hint _ (w844427 i), w062821]
  exact fun h => w136572 (w229057
    (Subfield.closure_mono (Set.image_mono (by rintro y ⟨⟨x, hx⟩, hy⟩; exact ⟨⟨a x, hx⟩, hy⟩))) h)

end w439130.w611278.w561494.w905897

namespace w439130.w611278.w561494

public theorem w227575 : w130149 := w905897.w606333 w905897.w734290

end w439130.w611278.w561494
