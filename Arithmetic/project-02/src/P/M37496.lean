import P.M47433
import P.M32220

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem w276509 {p : Prop} {n : ℤ} (h : p → 0 ≤ n) : 0 ≤ if p then n else 0 := by
  split_ifs with hp
  exacts [h hp, le_rfl]

theorem w600380 : w840326 := by
  intro G K W hSt hBD L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2 hg w713276
  have hC := G.w482450
  have hV := hM.tow398337
  obtain ⟨f1, f2, -, w816711⟩ := (K.skel L S).2.2.2.1 β hβ h2
  have tt := (w816711 _ (S.w093545.mpr f1)).mpr (.inr rfl)
  obtain ⟨s, H, s0, s1, s2, H0, H1, w747348, w583709, w462446, w810668⟩ := hBD L Ω F t hB X b S M hM β hβ h2 w713276
  have st := hSt L Ω F t hB X b S M hM β hβ h2.le
  unfold w289150.w678714
  generalize S.w278090 β = φ at *
  have w007793 : ∀ δ ∈ S.v259673, M.w199037 s H δ ≠ 0 := fun δ hδ => by
    have : M.v δ.1 ((s δ.1)⁻¹ • H δ) = 1 := by
      rw [hV.w098248, (H0 δ hδ).2, map_inv₀, inv_mul_cancel₀ ((map_ne_zero _).mpr (s0 _))]
    exact (hV.w978195 this.le).mp this
  have n1 := S.w093545.mpr hβ
  have w570428 := S.w093545.mpr f1
  have ne : S.w224517 φ ≠ S.w224517 β := fun h => f2 (S.w818513 h)
  obtain ⟨u, u0, u1, w780697, w991243⟩ : ∃ u : ∀ i, S.K i, (∀ i, i ≠ (S.w224517 β).1 → u i = 0) ∧
      (S.w224517 β).2.v121985 (u (S.w224517 β).1) = -1 ∧ (S.w224517 φ).2.v121985 (u (S.w224517 φ).1) = 1 ∧
      ∀ δ ∉ S.v259673, δ.1 = (S.w224517 β).1 → δ.2.v121985 (u δ.1) = 0 := by
    clear w583709 w462446 st w816711 h2
    generalize S.w224517 β = ψ at *
    generalize S.w224517 φ = χ at *
    obtain ⟨i, Q⟩ := ψ
    obtain ⟨_, P⟩ := χ
    obtain rfl := tt
    obtain ⟨T, t1, t2, w823203, -⟩ := hC.w638338 L _ P Q hg fun h => ne (h ▸ rfl)
    refine ⟨Pi.single _ T, fun j hj => Pi.single_eq_of_ne hj _, by simpa using t2, by simpa using t1, ?_⟩
    rintro ⟨_, R⟩ hR rfl
    simpa using w823203 R (fun h => hR (h ▸ w570428)) fun h => hR (h ▸ n1)
  have unit : ∀ δ ∈ S.v259673, δ.1 = (S.w224517 β).1 → u δ.1 * M.w199037 s H δ ≠ 0 ∧ δ.2.v121985 (u δ.1 * M.w199037 s H δ) = 0 := by
    intro δ hδ h
    have nz : ∀ {γ : S.w931005}, γ.2.v121985 (u γ.1) ≠ 0 → u γ.1 ≠ 0 := fun h e => h (by rw [e, w877358.v511322])
    rcases (w816711 δ hδ).mp h with rfl | rfl <;>
      exact ⟨mul_ne_zero (nz (by omega)) (w007793 _ hδ), by rw [hC.w633397 _ _ _ _ _ (nz (by omega)) (w007793 _ hδ)]; omega⟩
  let c : S.w931005 → L := fun δ => δ.2.val (u δ.1 * M.w199037 s H δ)
  obtain ⟨y₁, hy⟩ := approx hC S S.v259673 (fun δ => algebraMap L _ (c (S.w224517 δ)) / M.w199037 s H δ)
    fun δ => 1 - δ.2.v121985 (M.w199037 s H δ)
  let y : ∀ i, S.K i := fun i => if i = (S.w224517 β).1 then u i else y₁ i
  have off : ∀ δ ∈ S.v259673, δ.1 ≠ (S.w224517 β).1 →
      (δ.2.v494659 0 (y δ.1 * M.w199037 s H δ) ∧ δ.2.val (y δ.1 * M.w199037 s H δ) = c (S.w224517 δ)) ∧ c δ = 0 := fun δ hδ h => by
    refine ⟨w849505 hC _ ?_, (w849505 hC δ.2 (.inl (by rw [u0 _ h]; simp))).2⟩
    have := δ.2.w058150 hC.w633397 (hy δ hδ) (.inr (le_refl (δ.2.v121985 (M.w199037 s H δ))))
    rwa [sub_add_cancel, sub_mul, div_mul_cancel₀ _ (w007793 δ hδ), ← show y δ.1 = y₁ δ.1 from if_neg h] at this
  have on : ∀ δ : S.w931005, δ.1 = (S.w224517 β).1 → y δ.1 = u δ.1 := fun δ h => if_pos h
  have ap : S.w355524 {(S.w224517 β).1} := fun γ hγ h1 h2 => S.other γ (S.w842525.mp hγ) (h2.trans h1.symm)
  obtain ⟨a, a1, a2, a3⟩ := W.twist L Ω F t hB X b S M hM s H {(S.w224517 β).1} ∅ y s0 H0 ap
    (by
      rintro _ rfl
      rw [hg, show S.v259673.filter (·.1 = (S.w224517 β).1) = {S.w224517 φ, S.w224517 β} from ?_, Finset.sum_pair ne, w583709, w462446]
      · norm_num
      ext γ
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun h => ((w816711 γ h.1).mp h.2).symm, ?_⟩
      rintro (rfl | rfl)
      exacts [⟨w570428, tt⟩, ⟨n1, rfl⟩])
    (fun δ hδ => by
      have w472162 := S.w093545.mpr hδ
      by_cases h1 : δ.1 = (S.w224517 β).1
      · rw [(off _ w472162 (ap δ hδ h1)).1.2, S.w460929, on δ h1]
        exact ⟨.inr (unit δ hδ h1).2.ge, rfl⟩
      refine ⟨(off δ hδ h1).1.1, (off δ hδ h1).1.2.trans ?_⟩
      by_cases h3 : (S.w224517 δ).1 = (S.w224517 β).1
      · rw [on _ h3]
      · rw [(off _ w472162 h3).1.2, S.w460929, (off _ w472162 h3).2, (off δ hδ h1).2])
    fun δ hδ h => have h := h.resolve_right (Finset.notMem_empty δ)
      .inr (on δ h ▸ (w991243 δ hδ h).ge)
  have w076362 : ∀ δ ∈ S.v259673, (S.w224517 δ).1 = (S.w224517 β).1 → M.v δ.1 (s δ.1 • a) = 1 ∧
      δ.2.v121985 (M.red δ.1 (s δ.1 • a)) = -δ.2.v121985 (M.w199037 s H δ) := fun δ hδ h => by
    obtain ⟨⟨h1, h3⟩, -⟩ := off δ hδ fun e => ap δ hδ e h
    obtain ⟨h4, h5⟩ := unit _ (S.w093545.mpr hδ) h
    have w911673 := h3.trans_ne (((S.w224517 δ).2.v385516 hC h4 (.inr h5.ge)).mpr h5)
    have h7 : y δ.1 * M.w199037 s H δ ≠ 0 := fun e => w911673 ((δ.2.v089108 hC h1).mpr (.inl e))
    have w376869 := (δ.2.v385516 hC h7 h1).mp w911673
    rw [hC.w633397 _ _ _ _ _ (left_ne_zero_of_mul h7) (w007793 δ hδ), ← (a1 _).2] at w376869
    exact ⟨(hV.w978195 (a1 _).1).mpr ((a1 _).2 ▸ left_ne_zero_of_mul h7), by omega⟩
  obtain ⟨p1, p2⟩ := w076362 β hβ rfl
  obtain ⟨w087246, w105579⟩ := w076362 φ f1 tt
  have z : v248950 (M.v895175 (S.w224517 β).1) a = 0 := (st a _ _ p1 w087246).trans (by rw [if_pos f2]; omega)
  rw [s1, one_smul] at p1 p2
  have a0 : a ≠ 0 := fun h => by simp [h] at p1
  have reg : ∀ x, M.v895175 (S.w224517 β).1 x → 0 ≤ x.v121985 a := by
    rintro x ⟨γ, h1, h3⟩
    by_cases hγ : γ ∈ S.v259673
    swap
    · exact (a3 γ hγ (.inl h1) x h3).resolve_left a0
    have A : ∀ δ ∈ S.v259673, M.Over x δ → x.v121985 (H δ) = 0 → 0 ≤ x.v121985 a := fun δ hδ h4 h5 => by
      have h0 : H δ ≠ 0 := fun e => s0 δ.1 (by simpa [e] using (H0 δ hδ).2.symm)
      have := (a2 δ hδ x h4).resolve_left (mul_ne_zero a0 h0)
      rwa [hC.w633397 _ _ _ _ _ a0 h0, h5, add_zero] at this
    rcases (w816711 γ hγ).mp h1 with rfl | rfl <;> rw [M.w506214] at h3
    exacts [A β hβ h3 ((H1 x).1 h3), A φ f1 h3 ((H1 x).2 h3)]
  have none : ∀ x, M.v895175 (S.w224517 β).1 x → x.v121985 a = 0 := fun x hx => by
    by_contra h
    rw [w340256 _ a (hC.w907986 Ω F a a0).toFinset fun x _ h => by simpa using h,
      Finset.sum_eq_zero_iff_of_nonneg fun x _ => w276509 (reg x)] at z
    exact h (by simpa [hx] using z x (by simpa using h))
  refine ⟨a, (s φ.1 • a)⁻¹, (s φ.1)⁻¹, ⟨fun x hx => .inr (reg x hx), p1, by omega⟩, ⟨fun x hx => ?_, ?_, ?_⟩,
    inv_ne_zero (s0 _), by rw [map_inv₀, w012748, s2, neg_neg], ?_⟩
  · refine x.w981085 hC (smul_ne_zero (s0 _) a0) ?_
    rw [Algebra.smul_def, x.w107207 hC.w633397 hC.w041664 (s0 _), none x (tt ▸ hx)]
  · rw [map_inv₀, w087246, inv_one]
  · rw [hV.w675989 w087246, φ.2.w926864 hC.w633397 ((hV.w978195 w087246.le).mp w087246)]
    omega
  · rw [smul_inv₀, mul_smul_comm, mul_inv_cancel₀ a0, Algebra.algebraMap_eq_smul_one]

end w439130.w902588.w281130
