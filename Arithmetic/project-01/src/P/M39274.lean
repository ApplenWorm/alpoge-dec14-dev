import P.M32477
import P.M27245
import P.M62632
import P.M15359
import P.M22247
import P.M36425
import P.M41044

set_option autoImplicit false
namespace w675311.D
open MvPolynomial hiding funext
open IsLocalRing w675311.B w675311.B.w561525 w740347.w196953.J
theorem w310973 : w211197 → v698914 → v774258 → w800723 := by
  intro o w130284 pr N n d a b K _ _ O I m w942729 R _ _ x V y D w511031 ⟨hV, v3, w490815⟩ w357546
  obtain ⟨-, -, w974855, e₀, cn⟩ := w130284 N n d a b K O I m w942729
  have nN : n + 1 ≤ N := ((o.w727006 N n O _).2 w942729).2.2 inferInstance
  have w552650 : (I.comap (map O.subtype)).map (map O.subtype) = I := (o.closure N K K O O (RingHom.id _) I fun _ => rfl).1
  have w237090 : v609327 I = I := le_antisymm (W.w759631.v113605 m).2 (v191352.w654590 I)
  obtain ⟨ψ, hψ, w000881⟩ : ∃ ψ : O →+* R, (∀ t, ψ t = algebraMap K R t) ∧ ∀ (z : Fin N → R) f, aeval z (map O.subtype f) = eval₂ ψ z f :=
    ⟨(algebraMap K R).comp O.subtype, fun _ => rfl, fun z f => eval₂_map _ _ _ f⟩
  have w513829 : ∀ f ∈ I.comap (map O.subtype), ∀ k, homogeneousComponent k f ∈ I.comap (map O.subtype) := fun f h k =>
    Ideal.mem_comap.2 (w074002.v926915 O.subtype k f ▸ ((o.w727006 N n K I).1 d a b m).2.1 _ h k)
  have w611616 : ∀ f ∈ I.comap (map O.subtype), ∀ k, f.IsHomogeneous k → eval₂ ψ x f = 0 := fun f h k q =>
    (w000881 x f).symm.trans ((w511031.1 _ k (q.map _)).1 h)
  have x0 : ∀ l, x l ≠ 0 := fun l z => w974855 l (v191352.w654590 _ (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2
    ((w511031.1 _ 1 ((isHomogeneous_X O l).map _)).2 (by rw [map_X, aeval_X, z])))))
  have w848893 : ∀ c : K, algebraMap K R c ∈ V → c ∈ O := fun c h => hV.le h
  have can := W.w492572.w721748 w942729.smooth
  simp only [w000881] at v3 w490815
  generalize I.comap (map O.subtype) = J at v3 w490815 w552650 w513829 w611616 can cn
  have w462872 : ∀ (k : Type) [Field k] (φ : ResidueField O →+* k) w, w662836 J (φ.comp (residue O)) w → ∀ f ∈ w156835 J,
      eval₂ (φ.comp (residue O)) w f = 0 := fun k _ φ w h f q =>
    (eval₂_map _ _ _ f).symm.trans (((v191352.w892805 _ φ w).2 ((v191352.w164572 _ J φ w).2 h)).2 _ q)
  generalize w156835 J = P at v3 w490815 cn w462872
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have w106960 : x ≠ 0 := fun z => x0 (Classical.arbitrary _) (congrFun z _)
  obtain ⟨z, w084346, w846178⟩ : ∃ z : Fin N → Fin N → R, (∀ l j, z l j = x j / x l) ∧ ∀ l, (x l)⁻¹ • x = z l := ⟨_, fun l j => (div_eq_inv_mul _ _).symm, fun _ => rfl⟩
  have w617143 : ∀ l, z l l = 1 := fun l => (w084346 l l).trans (div_self (x0 l))
  have w959335 : ∀ l (f : v288669 N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f = eval₂ ψ x f / x l ^ k := fun l f k h => by rw [← w846178, w074002.v081207 ψ _ _ h, inv_pow, div_eq_inv_mul]
  have w796129 : ∀ l, ∀ f ∈ J, ∀ k, f.IsHomogeneous k → eval₂ ψ (z l) f = 0 := fun l f q k h => by rw [w959335 l _ _ h, w611616 f q k h, zero_div]
  have w569478 : ∀ l (f : v288669 N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f ∈ V ∧ (V.valuation (eval₂ ψ (z l) f) < 1 ↔ f ∈ P) := fun l f k h => by
    rw [w959335 l f k h]
    exact v3 f k l h
  have v1 : ∀ l (f : v288669 N O) k, f.IsHomogeneous k → f ∉ P → V.valuation (eval₂ ψ (z l) f) = 1 := fun l f k h a =>
    ((V.valuation_le_one_iff _).2 (w569478 l f k h).1).eq_of_not_lt (mt (w569478 l f k h).2.1 a)
  have w170666 : ∀ l j, z l j ∈ V := fun l j => by simpa only [eval₂_X] using (w569478 l (X j) 1 (isHomogeneous_X _ j)).1
  have w609981 : ∀ t, ψ t ∈ V := fun t => by simpa only [eval₂_C] using (w569478 (Classical.arbitrary _) (C t) 0 (isHomogeneous_C _ t)).1
  have w269817 : ∀ l (w : R), ∃ (c : K) (f g : v288669 N O), V.valuation (eval₂ ψ (z l) f) = 1 ∧ V.valuation (eval₂ ψ (z l) g) = 1 ∧
      w = algebraMap K R c * (eval₂ ψ (z l) f / eval₂ ψ (z l) g) := fun l w => by
    obtain ⟨c, f, g, s, w747348, w583709, w462446, w810668, e⟩ := w490815 w
    exact ⟨c, f, g, v1 l f s w747348 w462446, v1 l g s w583709 w810668, by
      rw [w959335 l f s w747348, w959335 l g s w583709, div_div_div_cancel_right₀ (pow_ne_zero s (x0 l)), ← e]⟩
  have w667821 : ∀ U : ValuationSubring R, (∀ t, ψ t ∈ U) → ∃ (l : Fin N) (S : Fin n → Fin N) (d' : ℕ) (F : Fin (N - (n + 1)) → v288669 N O)
      (κ : Fin (N - (n + 1)) → Fin N), (∀ j, F j ∈ J ∧ (F j).IsHomogeneous d') ∧ (∀ j, z l j ∈ U) ∧ U.valuation (eval₂ ψ (z l) (v015178 F id κ)) = 1 ∧
        V.valuation (eval₂ ψ (z l) (v015178 F id κ)) = 1 ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := fun U h => by
    obtain ⟨l₀, hl⟩ := w561525.w641148 U x0
    simp only [← w084346] at hl
    obtain ⟨φ, w, -, b, e⟩ := w620623 ψ h hl
    obtain ⟨k, _, φ', x', n0, hx⟩ := pr N O (ResidueField U) ((residue U).comp φ) (residue U ∘ w) fun q => one_ne_zero
      (((residue U).map_one.symm.trans (congrArg (residue U) (Subtype.ext ((b l₀).trans (w617143 l₀)).symm))).trans (congrFun q l₀))
    have un : ∀ (f : v288669 N O) s, f.IsHomogeneous s → eval₂ (φ'.comp (residue O)) x' f ≠ 0 → U.valuation (eval₂ ψ (z l₀) f) = 1 := fun f s q r => by
      rw [← e]
      exact (U.valuation_eq_one_iff _).1 ((residue_ne_zero_iff_isUnit _).1 fun t => r (hx f s q ((eval₂_comp_left _ _ _ f).symm.trans t)))
    have on : ∀ f ∈ J, eval₂ (φ'.comp (residue O)) x' f = 0 := w074002.all w513829 (P := RingHom.ker (eval₂Hom (φ'.comp (residue O)) x')) fun f q s r =>
      by_contra fun t => (w884068.1 (un f s r t)).1 (w796129 l₀ f q s r)
    obtain ⟨l, w702372⟩ := Function.ne_iff.1 n0
    obtain ⟨d', F, S, κ, f1, f2, r⟩ := w074002.w667821 o.w747954 o.gen _ w513829 can x' l w702372 on
    have hm := (o.gen N O _ F).2.2.1 d' _ (fun j => (f1 j).2) id κ
    have u1 : U.valuation (z l₀ l) = 1 := by simpa only [eval₂_X] using un (X l) 1 (isHomogeneous_X _ l) (by rwa [eval₂_X])
    have w476996 : z l = (z l₀ l)⁻¹ • z l₀ := funext fun j => by
      rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, w084346, w084346, w084346, div_div_div_cancel_right₀ (x0 l₀)]
    refine ⟨l, S, d', F, κ, f1, fun j => ?_, ?_, v1 l _ _ hm fun q => f2 (w462872 k φ' x' ⟨n0, on⟩ _ q), r⟩
    · rw [w476996]
      exact mul_mem (w884068.1 u1).2.2 (hl j)
    · rw [w476996, w074002.v081207 ψ _ _ hm, map_mul, map_pow, map_inv₀, u1, un _ _ hm f2, inv_one, one_pow, one_mul]
  have w556193 : ∀ (l : Fin N) (S : Fin n → Fin N) (F : Fin (N - (n + 1)) → v288669 N O) (κ : Fin (N - (n + 1)) → Fin N), (∀ j, eval₂ ψ (z l) (F j) = 0) →
      V.valuation (eval₂ ψ (z l) (v015178 F id κ)) = 1 → (∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) →
      ∀ u : Fin n → R, (∀ i, u i ∈ V) → V.valuation (w707046 D u) ≤ V.valuation (w707046 D fun k => z l (S k)) := fun l S F κ w085608 a r u hu => w561525.bound D fun i => by
    have k := w307190 D ψ w609981 (fun t b => (congrArg (D b) (hψ t)).trans ((D b).map_algebraMap _)) (w170666 l) F κ w085608 a
      (M := Submodule.span V (Set.range fun k => w561525.w269440 D (z l (S k)))) fun j h => by
        by_cases e : j = l
        · rw [e, w617143, show w561525.w269440 D (1 : R) = 0 from funext fun b => (D b).map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨k, rfl⟩ : j ∈ Set.range S := by_contra fun b => h ((r j).2 ⟨e, b⟩)
          exact Submodule.subset_span ⟨k, rfl⟩
    obtain ⟨c, f, g, w747348, w583709, e⟩ := w269817 l (u i)
    have w752463 : c ∈ O := w848893 c (w074002.w220534 (u := eval₂ ψ (z l) f / eval₂ ψ (z l) g) (by rw [map_div₀, w747348, w583709, div_one]) (by rw [← e]; exact hu i))
    have k' := k (C ⟨c, w752463⟩ * f)
    rw [eval₂_mul, eval₂_C] at k'
    rw [e, ← mul_div_assoc, ← hψ ⟨c, w752463⟩]
    exact w972899 D (a := ⟨_, mul_mem (w609981 _) (w884068.1 w747348).2.1⟩) (b := ⟨_, (w884068.1 w583709).2.1⟩) (w884068.1 w583709).2.2 k' (k g)
  obtain ⟨l₀, S₀, d₀, F₀, w568087, f₀, -, -, u₀, r₀⟩ := w667821 V w609981
  have c₀ := w556193 l₀ S₀ F₀ w568087 (fun j => w796129 _ _ (f₀ j).1 _ (f₀ j).2) u₀ r₀
  have nz : ∀ {a b : R}, a ≠ 0 → V.valuation a ≤ V.valuation b → b ≠ 0 := fun a h b => a (by rwa [b, map_zero, le_zero_iff, map_eq_zero] at h)
  obtain ⟨u, hu, u0⟩ := w074002.w667647 (V := V) D (fun w => by
    obtain ⟨c, f, g, w747348, w583709, e⟩ := w269817 l₀ w
    refine ⟨c, _, (V.valuation_le_one_iff _).1 ?_, e⟩
    rw [map_div₀, w747348, w583709, div_one]) w357546.dual
  have w873201 := nz u0 (c₀ u hu)
  refine ⟨_, w873201, c₀, fun M g w113447 le U hU => ?_⟩
  have w810275 : ∀ t, ψ t ∈ U := fun t => by
    rw [hψ]
    exact hU t t.2
  obtain ⟨l, S, d', F, κ, f1, w382939, w425992, w371077, r⟩ := w667821 U w810275
  refine ⟨fun k => z l (S k), fun k => w382939 _, ?_⟩
  rw [one_mul]
  have w605472 : w803620.w387038 (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ w802443.v874003 n) := by
    have := w802443.w357546 (w802443.v874003 n) w357546
    rwa [show y ∘ w802443.v874003 n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  have int : ∀ W : ValuationSubring R, (∀ a, algebraMap K R a ∈ W) → (∀ j, z l j ∈ W) → W.valuation (eval₂ ψ (z l) (v015178 F id κ)) = 1 →
      W.valuation g ≤ W.valuation (w707046 D fun k => z l (S k)) ^ M := fun W a b e => by
    rw [← w846178] at e
    simp only [w084346] at b ⊢
    exact (o.w906183 N n d' 0 M K O R _ Empty Unit ψ F Empty.elim _ Fin.elim0 (fun _ => x) _ g (fun j => (f1 j).2)
      (fun _ => ((o.gen N O _ F).1 R ψ x).1.2 ⟨w106960, fun j => w611616 _ (f1 j).1 _ (f1 j).2⟩)
      (fun t => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) (fun i => i.elim0) (top_le_iff.1 (w511031.2.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w h => .inr ⟨(), h⟩))) w605472
      (w802443.w113447 (w802443.v874003 n) w113447) W a (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => id) (fun _ => κ) fun _ => ⟨r, x0 l, b, e⟩).trans_eq (congrArg (W.valuation · ^ M)
        (Matrix.det_submatrix_equiv_self (⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩ : Unit × Fin n ≃ Fin n) (Matrix.of fun a b => D a (x (S b) / x l))))
  obtain ⟨δ0, -, w302050⟩ := w884068.1 w425992
  have le' := w556193 l S F κ (fun j => w796129 _ _ (f1 j).1 _ (f1 j).2) w371077 r _ fun k => w170666 l₀ (S₀ k)
  have w288486 := nz w873201 le'
  have w049534 := (w095216 w288486 M).1 (le.trans (pow_le_pow_left₀ zero_le le' M))
  obtain ⟨T, _, d₁, G, g1, g2⟩ := w074002.w083519 O.subtype w513829
  have w139606 : w597018 (w910061 O.subtype G) x := ⟨w106960, fun f k h => (SetLike.ext_iff.1 (g2.trans ((congrArg v609327 w552650).trans w237090)) f).trans (w511031.1 f k h)⟩
  have fr : IsFractionRing (Algebra.adjoin K (Set.range fun j => x j / x l)) R := w990954.w348245 (top_le_iff.1 (w511031.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨a, b, rfl⟩
    rw [← div_div_div_cancel_right₀ (x0 l)]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)))))
  have w131807 : Algebra.Smooth K (Algebra.adjoin K (Set.range fun j => x j / x l)) := o.w151587 N _ d₁ K R _ (w910061 O.subtype G) x l (fun j => (g1 j).2.map _)
    (w074002.v275329 o.gen o.w891976 (fun j => (g1 j).2.map _) (w074002.v745273 _ can g2) w139606) w139606 (x0 l)
  have w523663 := o.w855850 K (Algebra.adjoin K (Set.range fun j => x j / x l))
  have w332852 : ∀ j, z l j ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := fun j => Algebra.subset_adjoin ⟨j, (w084346 l j).symm⟩
  have w212861 : eval₂ ψ (z l) (v015178 F id κ) ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := eval₂_mem (fun _ _ => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) w332852
  obtain ⟨s, hs⟩ := w225675 _ w212861 δ0 fun W a b => (w095216 w288486 M).1 (int W (fun t => a _ (Subalgebra.algebraMap_mem _ t)) (fun j => a _ (w332852 j)) (w884068.2 ⟨δ0, a _ w212861, b⟩))
  have sV := mul_mem (pow_mem (w884068.1 w371077).2.1 s) w049534
  rw [w095216 w288486 M, ← inv_mul_cancel_left₀ (pow_ne_zero s δ0) (g / _), ← inv_pow]
  refine mul_mem (pow_mem w302050 s) ?_
  rw [← funext (w084346 l), Algebra.adjoin_range_eq_range_aeval] at hs
  obtain ⟨t, ht⟩ := hs
  obtain ⟨f, k, w331580, e⟩ := w575453 (algebraMap K R) (w617143 l) t
  have e1 : aeval (z l) (X l ^ e₀ * f) = aeval (z l) t := by rw [map_mul, map_pow, aeval_X, w617143, one_pow, one_mul, aeval_def, e, aeval_def]
  replace ht : aeval (z l) t = _ := ht
  have w503652 := (isHomogeneous_X_pow l e₀).mul w331580
  rw [← ht, ← e1] at sV ⊢
  generalize X l ^ e₀ * f = f' at sV w503652 ⊢
  have w730209 : ∀ f ∈ I, f.IsHomogeneous (e₀ + k) → aeval (z l) f = 0 := fun f q h => by
    rw [← w846178, aeval_def, w074002.v081207 _ _ _ h, ← aeval_def, (w511031.1 f _ h).1 q, mul_zero]
  by_cases q : f' ∈ I
  · rw [w730209 f' q w503652]
    exact zero_mem _
  obtain ⟨c, f₁, w747348, w583709, w462446⟩ := cn f' _ (Nat.le_add_right _ _) w503652 q
  have e2 := w730209 _ w462446 (w503652.sub ((w747348.map _).C_mul c))
  rw [map_sub, map_mul, aeval_C, w000881, sub_eq_zero] at e2
  rw [e2] at sV ⊢
  exact mul_mem (hU c (w848893 c (w074002.w220534 (v1 l f₁ _ w747348 w583709) sV))) (eval₂_mem (fun _ _ => w810275 _) w382939)
end w675311.D
