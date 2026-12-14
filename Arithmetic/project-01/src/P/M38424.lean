import P.M93984
import P.M27245
import P.M62632
import P.M15359
import P.M24513

set_option autoImplicit false
namespace w675311.B
open MvPolynomial hiding funext
open w561525 w740347.w196953.J
theorem w198949 : w639336 → w617922 → w280273 := by
  intro o ib N n d K R _ _ _ _ O π I x hO ir m w942729 w511031 V y D ⟨hV, un, v3, w490815⟩ w357546
  obtain ⟨c, -, hc⟩ := o.w624103
  have fg : (Submodule.restrictScalars O (I.comap (map O.subtype)) ⊓ homogeneousSubmodule (Fin N) O (c (N + d))).FG := Submodule.FG.of_le (homogeneousSubmodule_fg _ _ _) inf_le_right
  obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have e : ∀ f, f ∈ Submodule.span O (Set.range G) ↔ f ∈ I.comap (map O.subtype) ∧ f.IsHomogeneous (c (N + d)) := fun f => by
    rw [hG]
    rfl
  have g1 := fun j => (e (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨rk, on⟩ := (hc (N + d)).2 N n d 0 0 K O _ le_rfl m w942729 q G hO e
  obtain ⟨sc, st⟩ := o.cut N n d 0 0 K O _ hO m w942729 q G (fun j => (g1 j).1) rk on
  have nN : n + 1 ≤ N := ((o.w727006 N n O _).2 w942729).2.2 inferInstance
  have w552650 : (I.comap (map O.subtype)).map (map O.subtype) = I := (o.closure N K K O O (RingHom.id _) I fun _ => rfl).1
  obtain ⟨-, w237090, w974855⟩ := w675311.W.w858929.w830468 o.sat m
  obtain ⟨ψ, hψ, w000881⟩ : ∃ ψ : O →+* R, (∀ t, ψ t = algebraMap K R t) ∧ ∀ f, aeval x (map O.subtype f) = eval₂ ψ x f :=
    ⟨(algebraMap K R).comp O.subtype, fun _ => rfl, fun f => eval₂_map _ _ _ f⟩
  have hd : ∀ j, (G j).IsHomogeneous (c (N + d)) := fun j => (g1 j).2
  have w507285 : ∀ j, eval₂ ψ x (G j) = 0 := fun j => (w000881 _).symm.trans ((w511031.1 _ _ ((hd j).map _)).1 (g1 j).1)
  clear e hG fg rk on hc g1
  generalize c (N + d) = d' at hd
  simp only [w000881] at v3 w490815
  generalize I.comap (map O.subtype) = J at w942729 v3 w490815 st w552650
  subst st
  have can : w487496 n 0 0 0 (gen G) fun _ _ => 1 := ((o.sat N O _).2.2.2.2.2.1 n 0 0 0 _).1 ⟨fun _ _ => by simpa using isHomogeneous_one (Fin N) O, fun k _ φ z z0 h => by
    obtain ⟨w, a, b⟩ := w942729.smooth k φ z z0 h
    exact ⟨w, 1, a, b, one_ne_zero, fun _ _ => by simp⟩⟩
  have x0 : ∀ l, x l ≠ 0 := fun l z => w974855 l ((w511031.1 _ 1 (isHomogeneous_X K l)).2 ((aeval_X x l).trans z))
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have w106960 : x ≠ 0 := fun z => x0 (Classical.arbitrary _) (congrFun z _)
  obtain ⟨z, w084346, w846178⟩ : ∃ z : Fin N → Fin N → R, (∀ l j, z l j = x j / x l) ∧ ∀ l, (x l)⁻¹ • x = z l := ⟨_, fun l j => (div_eq_inv_mul _ _).symm, fun _ => rfl⟩
  have w617143 : ∀ l, z l l = 1 := fun l => (w084346 l l).trans (div_self (x0 l))
  have w959335 : ∀ l (f : v288669 N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f = eval₂ ψ x f / x l ^ k := fun l f k h => by rw [← w846178, w990954.v081207 ψ h, inv_pow, div_eq_inv_mul]
  have w015573 : ∀ l j, eval₂ ψ (z l) (G j) = 0 := fun l j => by rw [w959335 l _ _ (hd j), w507285, zero_div]
  have w796129 : ∀ l, ∀ f ∈ v609327 (gen G), eval₂ ψ (z l) f = 0 := fun l => (((o.sat N O _).2.2.2.1 R ψ (z l)).1.2 (((o.gen N O _ G).1 R ψ (z l)).1.2
    ⟨fun h => one_ne_zero ((w617143 l).symm.trans (congrFun h l)), w015573 l⟩)).2
  have w411932 : ∀ l, ∀ f ∈ v609327 (v609327 (gen G) ⊔ Ideal.span {C π}), ∃ t, eval₂ ψ (z l) f = algebraMap K R π * eval₂ ψ (z l) t := fun l f h => by
    obtain ⟨e, s⟩ := h l
    obtain ⟨j, jJ, _, ht, s⟩ := Submodule.mem_sup.1 s
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 ht
    have a := congrArg (eval₂ ψ (z l)) s
    rw [eval₂_add, w796129 l j jJ, zero_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, w617143, one_pow, one_mul, hψ, mul_comm] at a
    exact ⟨t, a.symm⟩
  generalize v609327 (v609327 (gen G) ⊔ Ideal.span {C π}) = P at v3 w490815 w411932
  have w569478 : ∀ l (f : v288669 N O) k, f.IsHomogeneous k → eval₂ ψ (z l) f ∈ V ∧ (V.valuation (eval₂ ψ (z l) f) < 1 ↔ f ∈ P) := fun l f k h => by
    rw [w959335 l f k h]
    exact v3 f k l h
  have v1 : ∀ l (f : v288669 N O) k, f.IsHomogeneous k → f ∉ P → V.valuation (eval₂ ψ (z l) f) = 1 := fun l f k h a =>
    ((V.valuation_le_one_iff _).2 (w569478 l f k h).1).eq_of_not_lt (mt (w569478 l f k h).2.1 a)
  have w170666 : ∀ l j, z l j ∈ V := fun l j => by simpa only [eval₂_X] using (w569478 l (X j) 1 (isHomogeneous_X _ j)).1
  have w609981 : ∀ t, ψ t ∈ V := fun t => by simpa only [eval₂_C] using (w569478 (Classical.arbitrary _) (C t) 0 (isHomogeneous_C _ t)).1
  have hm := (o.gen N O _ G).2.2.1 d' (N - (n + 1)) hd
  have w667821 : ∀ U : ValuationSubring R, (∀ t, ψ t ∈ U) → ∃ (l : Fin N) (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N), (∀ j, z l j ∈ U) ∧
      U.valuation (eval₂ ψ (z l) (v015178 G ι κ)) = 1 ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := fun U h => by
    obtain ⟨l, hl⟩ := w561525.w641148 U x0
    simp only [← w084346] at hl
    obtain ⟨φ, w, -, b, e⟩ := w620623 ψ h hl
    obtain ⟨S, ι, κ, -, u, r⟩ := o.w747954 N n 0 0 0 d' O U _ φ G _ l w hd can (Subtype.ext ((b l).trans (w617143 l))) fun j => Subtype.ext ((e _).trans (w015573 l j))
    exact ⟨l, S, ι, κ, hl, (congrArg U.valuation (e _)).symm.trans ((U.valuation_eq_one_iff _).1 u), r⟩
  have w556193 : ∀ (l : Fin N) (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N), v015178 G ι κ ∉ P → (∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) →
      ∀ u : Fin n → R, (∀ i, u i ∈ V) → V.valuation (w707046 D u) ≤ V.valuation (w707046 D fun k => z l (S k)) := fun l S ι κ a r u hu => w561525.bound D fun i => by
    have k := w307190 D ψ w609981 (fun t b => (congrArg (D b) (hψ t)).trans ((D b).map_algebraMap _)) (w170666 l) (fun i => G (ι i)) κ (fun i => w015573 l _) (v1 l _ _ (hm ι κ) a)
      (M := Submodule.span V (Set.range fun k => w561525.w269440 D (z l (S k)))) fun j h => by
        by_cases e : j = l
        · rw [e, w617143, show w561525.w269440 D (1 : R) = 0 from funext fun b => (D b).map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨k, rfl⟩ : j ∈ Set.range S := by_contra fun b => h ((r j).2 ⟨e, b⟩)
          exact Submodule.subset_span ⟨k, rfl⟩
    obtain ⟨f, g, s, w747348, w583709, w462446, e⟩ := w490815 _ (hu i)
    rw [e, ← div_div_div_cancel_right₀ (pow_ne_zero s (x0 l)), ← w959335 l f s w747348, ← w959335 l g s w583709]
    exact w972899 D (a := ⟨_, (w569478 l f s w747348).1⟩) (b := ⟨_, (w569478 l g s w583709).1⟩) (w884068.1 (v1 l g s w583709 w462446)).2.2 (k f) (k g)
  obtain ⟨l₀, S₀, ι₀, w568087, -, u₀, r₀⟩ := w667821 V w609981
  have c₀ := w556193 l₀ S₀ ι₀ w568087 (fun h => ((w569478 l₀ _ _ (hm ι₀ w568087)).2.2 h).ne u₀) r₀
  have nz : ∀ {a b : R}, a ≠ 0 → V.valuation a ≤ V.valuation b → b ≠ 0 := fun a h b => a (by rwa [b, map_zero, le_zero_iff, map_eq_zero] at h)
  obtain ⟨u, hu, u0⟩ := w667647 D un.2.1 (fun h => ir.ne_zero (Subtype.ext h)) w357546.dual
  have w873201 := nz u0 (c₀ u hu)
  refine ⟨_, w873201, c₀, fun M g w113447 le U hU => ?_⟩
  have w810275 : ∀ t, ψ t ∈ U := fun t => by
    rw [hψ]
    exact hU t t.2
  obtain ⟨l, S, ι, κ, w382939, w425992, r⟩ := w667821 U w810275
  refine ⟨fun k => z l (S k), fun k => w382939 _, ?_⟩
  rw [one_mul]
  have w605472 : w803620.w387038 (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ w802443.v874003 n) := by
    have := w802443.w357546 (w802443.v874003 n) w357546
    rwa [show y ∘ w802443.v874003 n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  have int : ∀ W : ValuationSubring R, (∀ a, algebraMap K R a ∈ W) → (∀ j, z l j ∈ W) → W.valuation (eval₂ ψ (z l) (v015178 G ι κ)) = 1 →
      W.valuation g ≤ W.valuation (w707046 D fun k => z l (S k)) ^ M := fun W a b e => by
    rw [← w846178] at e
    simp only [w084346] at b ⊢
    exact (ib N n d' 0 M K O R _ Empty Unit ψ G Empty.elim _ Fin.elim0 (fun _ => x) _ g hd (fun _ => ((o.gen N O _ G).1 R ψ x).1.2 ⟨w106960, w507285⟩)
      (fun t => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) (fun i => i.elim0) (top_le_iff.1 (w511031.2.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w h => .inr ⟨(), h⟩))) w605472
      (w802443.w113447 (w802443.v874003 n) w113447) W a (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => ι) (fun _ => κ) fun _ => ⟨r, x0 l, b, e⟩).trans_eq (congrArg (W.valuation · ^ M)
        (Matrix.det_submatrix_equiv_self (⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩ : Unit × Fin n ≃ Fin n) (Matrix.of fun a b => D a (x (S b) / x l))))
  by_cases i : (algebraMap K R π)⁻¹ ∈ U
  · exact int U (w700363 ir hU i) w382939 w425992
  have w456326 : ∀ f, eval₂ ψ (z l) f ∈ U := fun f => eval₂_mem (fun _ _ => w810275 _) w382939
  obtain ⟨δ0, -, w302050⟩ := w884068.1 w425992
  have le' := w556193 l S ι κ (fun h => i (by
    obtain ⟨t, e⟩ := w411932 l _ h
    rw [show (algebraMap K R π)⁻¹ = eval₂ ψ (z l) t * (eval₂ ψ (z l) (v015178 G ι κ))⁻¹ from inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← e, mul_inv_cancel₀ δ0])]
    exact mul_mem (w456326 t) w302050)) r _ fun k => w170666 l₀ (S₀ k)
  have w288486 := nz w873201 le'
  have w049534 := (w095216 w288486 M).1 (le.trans (pow_le_pow_left₀ zero_le le' M))
  obtain ⟨w659517, -, bG, -⟩ := (o.gen N O _ G).2.2.2 K O.subtype
  have w821985 : v609327 (gen (w910061 O.subtype G)) = I := by
    rw [w659517]
    exact le_antisymm (((o.sat N K _).2.2.1 I ((Ideal.map_mono (o.sat N O _).1).trans w552650.le)).trans w237090.le) (w552650.ge.trans ((o.sat N O _).2.2.2.2.2.2 K O.subtype).1)
  have fr : IsFractionRing (Algebra.adjoin K (Set.range fun j => x j / x l)) R := w990954.w348245 (top_le_iff.1 (w511031.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨a, b, rfl⟩
    rw [← div_div_div_cancel_right₀ (x0 l)]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)))))
  have w131807 : Algebra.Smooth K (Algebra.adjoin K (Set.range fun j => x j / x l)) := o.w151587 N _ d' K R _ (w910061 O.subtype G) x l (fun j => (hd j).map _) ((bG _).2 sc)
    ⟨w106960, fun f k h => (SetLike.ext_iff.1 w821985 f).trans (w511031.1 f k h)⟩ (x0 l)
  have w523663 := o.w855850 K (Algebra.adjoin K (Set.range fun j => x j / x l))
  have w332852 : ∀ j, z l j ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := fun j => Algebra.subset_adjoin ⟨j, (w084346 l j).symm⟩
  have w212861 : eval₂ ψ (z l) (v015178 G ι κ) ∈ Algebra.adjoin K (Set.range fun j => x j / x l) := eval₂_mem (fun _ _ => by rw [hψ]; exact Subalgebra.algebraMap_mem _ _) w332852
  obtain ⟨s, hs⟩ := w225675 _ w212861 δ0 fun W a b => (w095216 w288486 M).1 (int W (fun t => a _ (Subalgebra.algebraMap_mem _ t)) (fun j => a _ (w332852 j)) (w884068.2 ⟨δ0, a _ w212861, b⟩))
  obtain ⟨k, hk⟩ := den ir (T := (eval₂Hom ψ (z l)).range) (fun t => ⟨C t, (eval₂_C _ _ _).trans (hψ t)⟩) (Set.range_subset_iff.2 fun j => ⟨X j, (eval₂_X _ _ _).trans (w084346 l j)⟩) hs
  obtain ⟨t, ht⟩ := w561525.v193183 (T := Set.range (eval₂ ψ (z l))) un.1 un.2.1 (mul_mem (pow_mem (w569478 l _ _ (hm ι κ)).1 s) w049534) (by
    rintro _ ⟨t, rfl⟩ h
    obtain ⟨f, a, b, e⟩ := w575453 ψ (w617143 l) t
    rw [← e] at h ⊢
    obtain ⟨t', e'⟩ := w411932 l f ((w569478 l f a b).2.1 h)
    exact ⟨_, ⟨t', rfl⟩, e'⟩) k hk
  rw [w095216 w288486 M, ← inv_mul_cancel_left₀ (pow_ne_zero s δ0) (g / _), ← ht, ← inv_pow]
  exact mul_mem (pow_mem w302050 s) (w456326 t)
end w675311.B
