import P.M18148
import P.M78605
set_option autoImplicit false

namespace w675311
open MvPolynomial w341306
namespace w802443
variable {k K σ τ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (ε : τ ≃ σ) {D : σ → Derivation k K K}

theorem w357546 {z : σ → K} (h : w803620.w387038 z D) : w803620.w387038 (z ∘ ε) (D ∘ ε) :=
  ⟨h.fg, (isTranscendenceBasis_equiv ε).2 h.tb, fun a b => (h.dual (ε a) (ε b)).trans (if_congr ε.apply_eq_iff_eq rfl rfl)⟩

theorem w113447 {m : ℕ} {g : K} (h : w803620.w161820 D m (fun _ => 1) g) : w803620.w161820 (D ∘ ε) m (fun _ => 1) g := fun O o => by
  obtain ⟨u, a, b⟩ := h O o
  have e : w740347.w196953.J.w707046 (D ∘ ε) (u ∘ ε) = w740347.w196953.J.w707046 D u := Matrix.det_submatrix_equiv_self ε (Matrix.of fun a b => D a (u b))
  exact ⟨u ∘ ε, fun i => a _, by rw [e]; exact b⟩

theorem on {N d : ℕ} {J : Type} {G : J → v288669 N k} {x : Fin N → K} (hG : ∀ j, (G j).IsHomogeneous d) (h : w597018 G x) : w662836 (gen G) (algebraMap k K) x := by
  have le : gen G ≤ RingHom.ker (aeval x : v288669 N k →ₐ[k] K) := Ideal.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    exact (h.2 _ d (hG j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩)
  exact ⟨h.1, fun f m => le m⟩
end w802443
open w802443

theorem w455197 : v119115 → w005902 → w559781 → w518864 → Integral → w906854 := by
  intro o _ w669737 cs int N n d E R J _ _ _ _ _ G l S x D hG pt a b e γ a0 w277002 w942729 can
  obtain ⟨e₀, u, u0, hu⟩ := o.reg N E J G (fun _ => d) hG
  have w510753 : w837952 e₀ (gen (w910061 (RingHom.id E) G)) := hu E (RingHom.id E) u0
  rw [show w910061 (RingHom.id E) G = G from _root_.funext fun j => map_id (G j)] at w510753
  refine ⟨e₀, fun k hk g hg => ?_⟩
  have w605472 : w803620.w387038 (Sum.elim Empty.elim fun u : Unit × Fin n => x (S u.2)) (D ∘ v874003 n) := by
    have := w357546 (v874003 n) pt.frame
    rwa [show (x ∘ S) ∘ v874003 n = Sum.elim Empty.elim fun u : Unit × Fin n => x (S u.2) from _root_.funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  have top : IntermediateField.adjoin E (Set.range (Fin.elim0 : Fin 0 → R) ∪ Set.range fun u : Unit × Fin N => x u.2) = ⊤ :=
    top_le_iff.1 (pt.top.ge.trans (IntermediateField.adjoin.mono _ _ _ (by
      rintro _ ⟨i, rfl⟩
      exact .inr ⟨((), i), rfl⟩)))
  obtain ⟨t, P, hP⟩ := w992543 (E := E) (x := x) (z := g * aeval x (w868153 γ l S) ^ k) (k := b * k) fun l' n0 => by
    have := w348245 pt.one pt.top n0
    have s : Algebra.Smooth E (Algebra.adjoin E (Set.range fun i => x i / x l')) := cs N _ d E R J G x l' hG w942729 pt.w630204 n0
    have := w669737 E (Algebra.adjoin E (Set.range fun i => x i / x l'))
    refine v509008 _ fun O hO => v485831 O a0 ?_
    have q := int N n d a b e 0 (a * k) E E R J Empty Unit (algebraMap E R) G γ l S Empty.elim Fin.elim0 (fun _ => x) (D ∘ v874003 n) g hG can
      (fun _ => ⟨on hG pt.w630204, pt.one⟩) (fun c => Subalgebra.algebraMap_mem _ c) (fun i => i.elim0) top w605472 (w113447 (v874003 n) hg) O (fun _ => l')
      (fun c => hO _ (Subalgebra.algebraMap_mem _ c)) (fun i => i.elim0) fun _ => ⟨n0, fun j => hO _ (Algebra.subset_adjoin ⟨j, rfl⟩)⟩
    rw [Fintype.prod_unique, ← aeval_def] at q
    rw [mul_div_assoc, pow_mul, ← div_pow, mul_pow, ← pow_mul, mul_comm k a]
    exact q
  obtain ⟨f, f1, f2⟩ := (w510753 (b * k) (hk.le.trans (Nat.le_mul_of_pos_left k w277002))).2 t P (fun i => (hP i).1) fun i j =>
    (pt.w630204.2 _ _ (((isHomogeneous_X_pow j t).mul (hP i).1).sub ((isHomogeneous_X_pow i t).mul (hP j).1))).2 (by
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, (hP i).2, (hP j).2]
      ring)
  refine ⟨f, f1, ?_⟩
  have z := (pt.w630204.2 _ _ ((hP l).1.sub ((isHomogeneous_X_pow l t).mul f1))).1 (f2 l)
  rw [map_sub, map_mul, map_pow, aeval_X, (hP l).2, pt.one, one_pow, one_mul, one_mul] at z
  exact (sub_eq_zero.1 z).symm

end w675311
