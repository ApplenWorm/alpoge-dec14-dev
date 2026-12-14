import P.M17918
set_option autoImplicit false

namespace w675311.C
open MvPolynomial w341306 w675311.E

theorem w557516.w684590 (o : w725441) {N c : ℕ} {k J : Type} [Field k] [IsAlgClosed k] [Fintype J] {G : J → v288669 N k} (s : w802996 c G) (f : v288669 N k) :
    f ∈ v609327 (gen G) ↔ ∀ x, w300491 G x → eval x f = 0 :=
  ⟨fun m x p => (((o.sat N k _).2.2.2.1 k (RingHom.id k) x).1.2 (((o.gen N k J G).1 k _ x).1.2 p)).2 f m,
    fun h => o.radical N c k J G s f k (RingHom.id k) fun x p => h x (((o.gen N k J G).1 k _ x).1.1 p)⟩

theorem w965237 : w725441 → w356168 := by
  intro o N d k J _ _ _ _ G _ c s
  simp only [w107962, ← w557516.w684590 o s]
  refine ⟨fun p _ => ⟨by_contra fun n => p.ne_top ((Ideal.eq_top_iff_one _).2 ((w557516.w684590 o s 1).2 fun x q => (n ⟨x, q⟩).elim)), fun a b _ _ => p.mem_or_mem⟩,
    fun h => ⟨fun t => (h 0).1.elim fun x q => one_ne_zero ((map_one (eval x)).symm.trans ((w557516.w684590 o s 1).1 (t.ge trivial) x q)),
      fun {a b} => (h _).2 a b (le_max_left _ _) (le_max_right _ _)⟩⟩
end w675311.C
