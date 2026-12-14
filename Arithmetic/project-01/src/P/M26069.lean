import P.M68290
import P.M27245
import P.M66281
import P.M62632
import P.M15359
import P.M24513

set_option autoImplicit false
namespace w675311.G
open MvPolynomial hiding funext
open w675311.B.w561525 w740347.w196953.J w675311.w124916
namespace w486047
variable {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R]
theorem w225675 (A : Subalgebra K R) [IsFractionRing A R] [IsIntegrallyClosed A] (O : ValuationSubring R) {q : R}
    (h : ∀ W : ValuationSubring R, (∀ w ∈ A, w ∈ W ∧ (O.valuation w = 1 → w⁻¹ ∈ W)) → q ∈ W) :
    ∃ a ∈ A, ∃ s ∈ A, O.valuation s = 1 ∧ q = a * s⁻¹ := by
  obtain ⟨S, hS⟩ : ∃ S : Submonoid A, ∀ s, s ∈ S ↔ O.valuation (s : R) = 1 :=
    ⟨{ carrier := {s | O.valuation (s : R) = 1}
       mul_mem' := fun {a b} p r => (map_mul O.valuation (a : R) b).trans (by rw [p, r, mul_one])
       one_mem' := map_one O.valuation }, fun _ => Iff.rfl⟩
  have le : S ≤ nonZeroDivisors A := fun s m =>
    mem_nonZeroDivisors_of_ne_zero fun z => (w884068.1 ((hS s).1 m)).1 (congrArg Subtype.val z)
  have := isIntegrallyClosed_of_isLocalization (Localization.subalgebra.ofField R _ le) _ le
  have i : IsIntegrallyClosedIn (Localization.subalgebra.ofField R _ le) R := (isIntegrallyClosed_iff_isIntegrallyClosedIn R).1 this
  have : IsIntegrallyClosedIn (Localization.subalgebra.ofField R _ le).toSubring R := i
  obtain ⟨a, s, m, e⟩ : q ∈ Localization.subalgebra.ofField R _ le := by_contra fun n => by
    obtain ⟨W, a, b⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (Localization.subalgebra.ofField R _ le).toSubring) n
    exact b (h W fun w e => ⟨a (Subalgebra.algebraMap_mem _ (⟨w, e⟩ : A)), fun u => a ⟨1, ⟨w, e⟩, (hS _).2 u, (one_mul _).symm⟩⟩)
  exact ⟨a, a.2, s, s.2, (hS s).1 m, e⟩
theorem v081207 {x : Fin N → R} (l : Fin N) {f : v288669 N K} {k : ℕ} (h : f.IsHomogeneous k) :
    eval₂ (algebraMap K R) (fun j => x j / x l) f = aeval x f / x l ^ k := by
  rw [show (fun j => x j / x l) = (x l)⁻¹ • x from funext fun j => div_eq_inv_mul _ _, w990954.v081207 _ h, inv_pow, div_eq_inv_mul, aeval_def]
theorem rep {x : Fin N → R} {O : ValuationSubring R} {l : Fin N} (x0 : x l ≠ 0) (m : ∀ j, x j / x l ∈ O) {a : R} (h : a ∈ v349236 K x O) :
    ∃ f g : v288669 N K, O.valuation (eval₂ (algebraMap K R) (fun j => x j / x l) g) = 1 ∧
      a = eval₂ (algebraMap K R) (fun j => x j / x l) f / eval₂ (algebraMap K R) (fun j => x j / x l) g := by
  obtain ⟨f, g, k, l', hf, hg, w253539, m', u, rfl⟩ := h
  refine ⟨f, g, ?_, by rw [v081207 l hf, v081207 l hg, div_div_div_cancel_right₀ (pow_ne_zero k x0)]⟩
  have v : O.valuation (x l' / x l) = 1 := w884068.2 ⟨div_ne_zero w253539 x0, m l', by rw [inv_div]; exact m' l⟩
  rw [v081207 l hg, ← div_mul_div_cancel₀ (pow_ne_zero k w253539), map_mul, u, ← div_pow, map_pow, v, one_pow, one_mul]
theorem w556193 {c : ℕ} {J : Type} {G : J → v288669 N K} {z : Fin N → R} {l : Fin N} {S : Fin n → Fin N} {ι : Fin c → J} {κ : Fin c → Fin N}
    (D : Fin n → Derivation K R R) (w617143 : z l = 1) (w015573 : ∀ j, eval₂ (algebraMap K R) z (G j) = 0)
    (r : ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) (V : ValuationSubring R) (hV : ∀ t, algebraMap K R t ∈ V) (w170666 : ∀ j, z j ∈ V)
    (δ : V.valuation (eval₂ (algebraMap K R) z (v015178 G ι κ)) = 1) (u : Fin n → R) (hu : ∀ i, ∃ f g : v288669 N K,
      V.valuation (eval₂ (algebraMap K R) z g) = 1 ∧ u i = eval₂ (algebraMap K R) z f / eval₂ (algebraMap K R) z g) :
    V.valuation (w707046 D u) ≤ V.valuation (w707046 D fun k => z (S k)) := bound D fun i => by
  have k := w307190 D (algebraMap K R) hV (fun t b => (D b).map_algebraMap _) w170666 (fun i => G (ι i)) κ (fun i => w015573 _) δ
    (M := Submodule.span V (Set.range fun k => w269440 D (z (S k)))) fun j h => by
      by_cases e : j = l
      · rw [e, w617143, show w269440 D (1 : R) = 0 from funext fun b => (D b).map_one_eq_zero]
        exact zero_mem _
      · obtain ⟨k, rfl⟩ : j ∈ Set.range S := by_contra fun b => h ((r j).2 ⟨e, b⟩)
        exact Submodule.subset_span ⟨k, rfl⟩
  obtain ⟨f, g, b, e⟩ := hu i
  have m : ∀ f : v288669 N K, eval₂ (algebraMap K R) z f ∈ V := fun f => eval₂_mem (fun _ _ => hV _) w170666
  rw [e]
  exact w972899 D (a := ⟨_, m f⟩) (b := ⟨_, m g⟩) (w884068.1 b).2.2 (k f) (k g)
theorem w113447 {D : Fin n → Derivation K R R} {m : ℕ} {g : R} (h : GT.v703907 D m g) : w803620.w161820 D m (fun _ => 1) g := fun O o => by
  obtain ⟨a, u, e⟩ := h O o.1 o.2
  refine ⟨fun j => u j, fun j => (u j).2, ?_⟩
  rw [e, map_mul, map_pow]
  exact mul_le_mul_left (O.valuation_le_one a) _
end w486047
open w486047 in
theorem w031134 : w369354 → w454377 → w549447 := by
  intro o w446746 N n K R _ _ _ _ x y D O ⟨d, I, w942729, cut, w511031⟩ w357546 hO
  have m₀ : w887255 n d 0 0 I := ⟨cut, w942729.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (w942729.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  obtain ⟨q, G, hG⟩ := B.w222120.w002935 I d
  have g1 := fun j => (hG (G j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨w237090, -, ⟨hd, sc', e, γ, can⟩, -⟩ := B.w222120.w047973 o.tow211197.tow639336.tov119115.tow566127.tow696729 o.w891976 m₀ g1 fun f p => B.w222120.w395834 ((hG f).2 p)
  have nN : n + 1 ≤ N := ((o.w727006 N n K _).2 w942729).2.2 inferInstance
  have w106960 : x ≠ 0 := fun z => (w675311.W.w858929.w830468 o.sat m₀).2.2 ⟨0, by omega⟩
    ((w511031.1 _ 1 (isHomogeneous_X K _)).2 ((aeval_X x _).trans (congrFun z _)))
  obtain ⟨B, hB, dom, ⟨l, x0, w676561⟩, h4⟩ := w446746 N K R x O w106960 hO
  have w332852 := (h4 l x0).1 w676561
  have w734432 : ∀ a, a ∈ v349236 K x O ↔ a ∈ B := fun a => by rw [← hB]; rfl
  have w507285 : ∀ j, aeval x (G j) = 0 := fun j => (w511031.1 _ _ (hd j)).1 (g1 j).1
  have w617143 : (fun j => x j / x l) l = 1 := div_self x0
  have w015573 : ∀ j, eval₂ (algebraMap K R) (fun j => x j / x l) (G j) = 0 := fun j => by rw [v081207 l (hd j), w507285, zero_div]
  obtain ⟨S, ι, κ, w736026, r⟩ : ∃ (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N),
      O.valuation (eval₂ (algebraMap K R) (fun j => x j / x l) (v015178 G ι κ)) = 1 ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S := by
    obtain ⟨φ, w, -, b, e⟩ := w620623 (algebraMap K R) hO w676561
    obtain ⟨S, ι, κ, -, u, r⟩ := o.w747954 N n 0 0 _ d K O _ φ G _ l w hd can (Subtype.ext ((b l).trans w617143)) fun j => Subtype.ext ((e _).trans (w015573 j))
    exact ⟨S, ι, κ, (congrArg O.valuation (e _)).symm.trans ((O.valuation_eq_one_iff _).1 u), r⟩
  have fr : IsFractionRing (Algebra.adjoin K (Set.range fun j => x j / x l)) R := w990954.w348245 (top_le_iff.1 (w511031.2.ge.trans (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨a, b, rfl⟩
    rw [← div_div_div_cancel_right₀ x0]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)))))
  have w131807 : Algebra.Smooth K (Algebra.adjoin K (Set.range fun j => x j / x l)) := o.w151587 N _ d K R _ G x l hd sc'
    ⟨w106960, fun f k h => (SetLike.ext_iff.1 w237090 f).trans (w511031.1 f k h)⟩ x0
  have w523663 := o.w855850 K (Algebra.adjoin K (Set.range fun j => x j / x l))
  have w636913 : ∀ w, w ∈ Algebra.adjoin K (Set.range fun j => x j / x l) ↔ ∃ f : v288669 N K, eval₂ (algebraMap K R) (fun j => x j / x l) f = w :=
    fun w => by rw [Algebra.adjoin_range_eq_range_aeval]; rfl
  have AB : Algebra.adjoin K (Set.range fun j => x j / x l) ≤ B := Algebra.adjoin_le (Set.range_subset_iff.2 w332852)
  have w110838 : ∀ a : R, (∀ O' : ValuationSubring R, v349236 K x O ⊆ O' → a ∈ O') → a ∈ v349236 K x O := fun a h => by
    obtain ⟨a, w845128, s, ms, u, rfl⟩ := w486047.w225675 (Algebra.adjoin K (Set.range fun j => x j / x l)) O fun W hW => h W fun w m => by
      obtain ⟨f, g, u, rfl⟩ := rep x0 w676561 m
      rw [div_eq_mul_inv]
      exact mul_mem (hW _ ((w636913 _).2 ⟨f, rfl⟩)).1 ((hW _ ((w636913 _).2 ⟨g, rfl⟩)).2 u)
    exact (w734432 _).2 (mul_mem (AB w845128) ((dom s (AB ms)).2 u))
  have δ0 := (w884068.1 w736026).1
  have w873201 : (w707046 D fun k => x (S k) / x l) ≠ 0 := fun b => by
    have h := w556193 D w617143 w015573 r ⊤ (fun _ => ValuationSubring.mem_top _) (fun _ => ValuationSubring.mem_top _)
      (w884068.2 ⟨δ0, ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩) y fun i => by
        obtain ⟨a, b, w277002, e⟩ := IsFractionRing.div_surjective (Algebra.adjoin K (Set.range fun j => x j / x l)) (y i)
        obtain ⟨f, w160708⟩ := (w636913 _).1 a.2
        obtain ⟨g, eg⟩ := (w636913 _).1 b.2
        refine ⟨f, g, w884068.2 ⟨fun z => nonZeroDivisors.ne_zero w277002 (Subtype.ext (eg.symm.trans z)), ValuationSubring.mem_top _,
          ValuationSubring.mem_top _⟩, ?_⟩
        rw [w160708, eg]
        exact e.symm
    have w630743 : w707046 D y = 1 := (congrArg Matrix.det (Matrix.ext fun a b => (w357546.dual a b).trans Matrix.one_apply.symm)).trans Matrix.det_one
    rw [b, w630743, map_zero, map_one] at h
    exact not_lt.2 h zero_lt_one
  refine ⟨⟨fun k => x (S k) / x l, ⟨fun k => (w734432 _).2 (w332852 _), w873201, fun u hu => w556193 D w617143 w015573 r O hO w676561 w736026 u fun i => rep x0 w676561 (hu i)⟩,
    fun M g w510753 => w110838 _ fun W hW => (w095216 w873201 M).1 ?_⟩, w110838⟩
  have w628812 : ∀ a ∈ B, a ∈ W := fun a m => hW ((w734432 a).2 m)
  have w212861 := AB ((w636913 _).2 ⟨v015178 G ι κ, rfl⟩)
  have w406260 : W.valuation (eval₂ (algebraMap K R) (fun j => x j / x l) (v015178 G ι κ)) = 1 := w884068.2 ⟨δ0, w628812 _ w212861, w628812 _ ((dom _ w212861).2 w736026)⟩
  rw [show (fun j => x j / x l) = (x l)⁻¹ • x from funext fun j => div_eq_inv_mul _ _] at w406260
  have w605472 : w803620.w387038 (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ w802443.v874003 n) := by
    have := w802443.w357546 (w802443.v874003 n) w357546
    rwa [show y ∘ w802443.v874003 n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  exact (o.w906183 N n d 0 M K K R _ Empty Unit (algebraMap K R) G Empty.elim _ Fin.elim0 (fun _ => x) _ g hd
    (fun _ => ((o.gen N K _ G).1 R _ x).1.2 ⟨w106960, w507285⟩) (fun t => Subalgebra.algebraMap_mem _ _) (fun i => i.elim0)
    (top_le_iff.1 (w511031.2.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w h => .inr ⟨(), h⟩))) w605472 (w802443.w113447 (w802443.v874003 n) (w486047.w113447 w510753)) W
    (fun a => w628812 _ (B.algebraMap_mem a)) (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => ι) (fun _ => κ)
    fun _ => ⟨r, x0, fun j => w628812 _ (w332852 j), w406260⟩).trans_eq (congrArg (W.valuation · ^ M)
      (Matrix.det_submatrix_equiv_self (⟨Prod.snd, fun i => ((), i), fun _ => rfl, fun _ => rfl⟩ : Unit × Fin n ≃ Fin n) (Matrix.of fun a b => D a (x (S b) / x l))))
end w675311.G
