import P.M66587
import P.M21020
import P.M24506

set_option autoImplicit false
noncomputable section
namespace w581521.Top.U
open Matrix Module w581521.L w581521.Lie

theorem w584467 (l1 : w810138.v804937) (on : w174642.w242089) {n g m : ℕ} {L : w148367 n} {J y : w295602 n ℝ} (c : w174642.v748001 L J g m) (h : y ∈ v202846 L J) :
    Nonempty (w174642.v748001 L y g m) := by
  obtain ⟨τ, a, b⟩ := on g n m L J c (connectedComponentIn_nonempty_iff.1 ⟨y, h⟩) y h
  exact ⟨{ c with τ₀ := τ, mem := a.1, w040329 := (((l1 g).1 τ a.1).2.2.2.2 _).2 b.symm }⟩
theorem w740484 (l1 : w810138.v804937) (on : w174642.w242089) (hc : w725101) (w524655 : w763747) (w511153 : w696546) (w939384 : w832049) (w641148 : w710439) (ext : w934732) (mv : w042696)
    (w384715 : w926680.w356848) : w209888.w009005 := fun D s w597550 => by
  obtain ⟨J, x, E', r, A, w738687, P, y⟩ := w524655 _ _ _ D.mem
    ⟨Nat.pos_of_ne_zero fun e => s.1 (funext fun i => (Fin.cast e i).elim0), s.2⟩
  have x' := connectedComponentIn_subset _ _ x
  have w379932 : D.X = v202846 D.L J := connectedComponentIn_eq x
  obtain ⟨w847787, w173738⟩ := not_or.1 fun h => w597550 (let ⟨g, m, ⟨c⟩⟩ := (w511153 _ _ _ x' _ _ _ P w738687).1 h
    ⟨g, m, w584467 l1 on c (w379932.le (mem_connectedComponentIn D.mem))⟩)
  obtain ⟨σ, z⟩ := w653426 P x' w847787
  have t : Aᵀ = A ∧ 2 ≤ r := by
    rcases (w939384 r A (Set.range P.μ) P.w133764.1 (Set.forall_mem_range.2 y) ⟨_, ⟨σ, rfl⟩, z⟩).resolve_left w173738 with h | h | h
    · exact (w062166 h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega
    · exact (w062166 h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega
    · exact ⟨(w062166 h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩
  obtain ⟨k, hk⟩ := w665068 hc ext mv r
  obtain ⟨p, E, p1, p2, cm, sp, e⟩ := w641148 {E'} (D.n + k + 3) (by simpa using w738687)
  obtain ⟨le, e⟩ := e E' (Finset.mem_singleton_self _)
  have := w738687.1
  have w085608 : 0 < finrank ℚ E' := finrank_pos
  obtain ⟨D', φ, a, l, f, P', F, w⟩ := hk (D := ⟨_, _, J, x'⟩) P w738687 cm le (le_trans (Nat.mul_le_mul_right _ (by omega)) e)
  obtain ⟨σ', u⟩ := (w σ).2 _ w037500
  have i := v890289 a.1
  refine ⟨D', _, (w825663 D'.L ℤ).det.natAbs, ⟨f, E, w988051 P' cm ⟨F, t.1, t.2, σ', u ▸ z⟩, fun _ σ ν v => (w σ).2 ν (w430956 (w σ).1 v),
    p, p1, p2, fun ν n1 w570428 g g1 g2 => sp ν n1 w570428 g g1 (g2.trans (le_add_right (le_add_right
      ((LinearMap.finrank_range_le _).trans_eq (finrank_fin_fun ℚ)))))⟩,
    w384715 D' ⟨fun h => z (funext fun i => ?_), (w598852 P' D'.mem).2⟩ (w197515 P' D'.mem cm F (by nlinarith))
      ⟨_, mem_connectedComponentIn D'.mem, E, r, A, P', cm, F, t⟩,
    ⟨1, one_pos, le_rfl, fun i j => by simp⟩, (LinearMap.finrank_range_of_inj i).trans (finrank_fin_fun ℚ), l.lie,
    fun y h => (congrArg (· ∈ D'.X) (add_zero _)).mp (l.mem y (w379932.le h)), by simp, f.2.trans (Submodule.span_mono ?_)⟩
  · have := P'.w375690 σ' i
    rw [show v337716 D'.y₀ = 0 from funext fun k => Complex.ofReal_eq_zero.2 (congrFun h k), w059037, w611040, zero_mulVec, u] at this
    simpa using (smul_eq_zero.1 this.symm).resolve_right (w369169.v164908 P' σ' i)
  · rintro _ ⟨ω, c, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨ω, v, c, rfl⟩
end w581521.Top.U
