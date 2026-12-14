import P.M13008
import P.M26789
import P.M72776

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w926680
open Matrix w380013 w380013.w559729
open w581521.w568236 (w636364 w254398 w660661 w126605 w411717 v011502 w206300 w251474 w862183 w809764)
open w692049 (w555103)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ Λ' : w476069.v574918 l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : w151962 n m R} {b : w151962 n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : w427199 n A}
  {Z Z' : w295602 n A}
open MvPowerSeries

variable (p m A) in
abbrev w673151 : Ideal (w413510 m A) := span (insert (p : w413510 m A) (Set.range X))
theorem w519514 : (p : w413510 m A) ∈ w673151 m p A := Ideal.subset_span (.inl rfl)
theorem w593582 (i) : X i ∈ w673151 m p A := Ideal.subset_span (.inr ⟨i, rfl⟩)
theorem w927700 (f : w413510 m A →+* B) {I : Ideal B} (h : (p : B) ∈ I) (h' : ∀ i, f (X i) ∈ I) {u} (e : u ∈ w673151 m p A) : f u ∈ I :=
  (Ideal.span_le.2 (Set.insert_subset (show f p ∈ I by rwa [map_natCast]) (Set.range_subset_iff.2 h')) : _ ≤ I.comap f) e
theorem v891008 (ok : a.v364617 p H μ Λ) (P : w590302 p A) (c : IsAdicComplete (w673151 m p A) (w413510 m A)) (x : R →+* A) : ∃ θ : R →+* w413510 m A,
    v974137 (w673151 m p A) (C.comp x) θ ∧ constantCoeff.comp θ = x ∧ ∀ i, θ (a.t i) = C (x (a.t i)) + X i := by
  have := P.2
  obtain ⟨θ, ⟨h, t⟩, -⟩ := ok.w368920 _ _ c w519514 (C.comp x) (fun i => C (x (a.t i)) + X i) fun i => by simpa using w593582 i
  exact ⟨θ, h, w862183.ext ok.w368920 (mem_span_singleton_self (p : A)) (fun f => by
    simpa using w927700 constantCoeff (mem_span_singleton_self (p : A)) (by simp) (h f)) fun i => by simp [t], t⟩

theorem w377887 (w644784 : w460388) (w603763 : w300258) (w356495 : w431382) (w109001 : w584579) : w894958 := fun s => by
  obtain ⟨c1, c0, K⟩ := v457408 s.hH.1
  obtain ⟨c2, -, w356495⟩ := w356495 _ _ s.H s.hH.1
  obtain ⟨w915672, -, w109001⟩ := w109001 s
  refine ⟨c1 + c2 + w915672, by omega, ?_⟩
  rintro p e rfl cp r m R R' _ _ a a' U V N I I' π x hx y g G' f F - ok w942729 ⟨hm, -, -, p1, p2, w042049⟩ g1 g2 fl fb w067924 fj w981309 w413949 w763453 w933947
  have hp := e.v.hp.1
  have w : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => abs_le.2 (by
    have := e.hH.2.2 i; have := (e.s.w i).2; omega)
  have K := K p _ hp (by omega) w
  have w356495 := w356495 ⊤ p _ hp (by omega) w _ _ _ ok
  obtain ⟨-, w101355, -, w811440, ⟨-, sσ⟩, -⟩ := w644784.2 p e
  obtain ⟨w382319, w144922, w382937, sat⟩ := r.w318654
  obtain ⟨-, l1, w418758, -⟩ := w603763 p 1 _ _ hp w101355 w811440
  obtain ⟨⟨Φ, w426113, -⟩, w050304, PB, -, un, -, w010438, -⟩ := w603763 p m _ _ hp w418758 (l1 _ r.w857491.1)
  obtain ⟨⟨Ψ, w334923, -⟩, w373693, PQ, -, -, -, w430135, -⟩ := w603763 p m _ _ hp w382319 w144922
  obtain ⟨θ, w507880, w742904, w321930⟩ := v891008 I.ok.1 w418758 w010438 f
  obtain ⟨F', w459039, w367924, w931733⟩ := v891008 I'.ok.1 w382319 w430135 F
  obtain ⟨β, hβ⟩ : ∃ β : w413510 m _ →+* w413510 m r.O, β = map r.ι := ⟨_, rfl⟩
  have eβ : Ψ.comp β = β.comp Φ := (un _ _ w430135 (C.comp (r.φ.comp r.ι)) (X · ^ p) fun i => Ideal.pow_mem_of_mem _ (w593582 i) _ hp.pos).unique
    ⟨RingHom.ext fun c => by simp [hβ, w334923.2.2.2], fun i => by simp [hβ, w334923.2.2.1]⟩
    ⟨RingHom.ext fun c => by simp [hβ, w426113.2.2.2, r.w857491.2.1], fun i => by simp [hβ, w426113.2.2.1]⟩
  have cβ : ∀ u, constantCoeff (β u) = r.ι (constantCoeff u) := fun u => hβ ▸ constantCoeff_map _ _
  have mm : ∀ M : w427199 e.s.N _, (M.map β).map constantCoeff = (M.map constantCoeff).map r.ι := fun M => Matrix.ext fun _ _ => cβ _
  have w541791 : ∀ i, π (I.c.t i) = I'.c.t i := fun i => by rw [(I.w541791 i).2, (I'.w541791 i).2, hm.2]
  have w981309 : ∀ u, F (π u) = r.ι (f u) := RingHom.congr_fun w981309
  have w059865 : F'.comp π = β.comp θ := w862183.ext I.ok.1.w368920 w519514 (fun u => by
    simpa [hβ, w981309] using sub_mem (w459039 (π u)) (w927700 β w519514 (fun i => by simpa [hβ] using w593582 i) (w507880 u))) fun i => by
      rw [RingHom.comp_apply, RingHom.comp_apply, w321930, w541791, w931733, ← w541791, w981309, hβ, map_add, map_C, map_X]
  have w628340 : θ.comp U.j = C.comp C := (w782877 w519514 (fun c => (sσ c).imp fun b q => q ▸ mem_span_singleton.1 (w811440 b))
    (x := (C.comp f).comp U.j) fun c => w507880 _).trans (by rw [RingHom.comp_assoc, fj])
  obtain ⟨G, w085608, -⟩ := K.w069961 I.ok.1 PB (w050304 _ w426113) θ
  obtain ⟨up, T, t1, t2⟩ := K.w361331 I.ok.1 PB I.ok.2.2 w085608 (Nat.lt_succ_self _) w101355 (j := θ.comp U.j) (by
    rw [w628340]; exact RingHom.ext fun c => (w426113.2.2.2 _).trans (congrArg C (r.w857491.1.2.2.2 c))) hx
  obtain ⟨G₁, f1, -⟩ := K.w069961 I'.ok.1 PQ (w373693 _ w334923) F'
  obtain ⟨G₂, f2, -⟩ := K.w069961 ok PQ (w373693 _ w334923) (F'.comp y)
  obtain rfl : G.map β = G₁ := by
    simpa [w697109] using K.w666010 I'.ok.1 PQ I.ok.1 (Γ := 1) (fun i => by
      rw [w373940, w286405, zero_add, one_mul, mul_one]; simp only [w541791, w042049]; rfl) (K.w999071 I.ok.1 V.pad p1) (by simp [w697109, p2]) f1
      (w059865 ▸ w013733 w085608 β eβ)
  have w915672 : w697109 Ψ (T.map β) G₂ (g.map F') := by
    have c := K.w666010 I'.ok.1 PQ ok (fun i => fl _) fb w067924 f1 f2
    obtain ⟨_, q⟩ := (w049925 up β).2.1
    rw [Matrix.map_mul, show (x.map V.j).map F' = (x.map (θ.comp U.j)).map β from Matrix.ext fun i j =>
      hm.1 ▸ RingHom.congr_fun w059865 _, w697109, Matrix.map_mul, mul_assoc, ← show _ = _ from w796729 t2 β eβ, ← mul_assoc, ← mul_assoc] at c
    exact w165959 (PQ.1.pow _) q c
  subst w367924
  have w983202 := w179757 (v599770 g1) F'
  obtain ⟨f', k, ⟨w456038, -, G₃, w207706, w383179⟩, t⟩ := w109001 p e rfl (by omega) r m R' a' _ _ (T.map constantCoeff) _ ok w942729 w413949 w763453 w933947
    (w179757 w983202 constantCoeff).1 (w215020 t1 _) (w013733 f2 _ (w037702 w603763 hp w334923).symm) (mm T ▸ w796729 w915672 _ (w037702 w603763 hp w334923).symm)
  obtain ⟨⟨z, κ⟩, ⟨w747348, w583709, ⟨w915132, w816711, w550517⟩, Y, t', w679729⟩, -⟩ := w356495 _ m _ Φ f' G₃ T k w426113 ((Ideal.isRadical_iff_quotient_reduced _).1
    fun b ⟨j, h⟩ => mem_span_singleton.2 (sat b (mem_span_singleton.1 (w382937.isPrime.mem_of_pow_mem j
      (map_pow r.ι b j ▸ v011502 r.ι h))))) w207706 t1 w456038 w383179
  have q : (F'.comp y, (g.map F')⁻¹) = (β.comp z, κ.map β) := (w356495 _ m _ Ψ _ _ _ _ w334923 inferInstance (w013733 w207706 r.ι r.w857491.2.1) (w215020 t1 β)
    (w179757 w456038 r.ι) ((mm T).symm ▸ w796729 w383179 r.ι r.w857491.2.1)).unique ⟨w860305 w983202, v165967 (w384863 g2 _) (w433939 w983202), ⟨_, f2, w665366 w915672 (w433939 w983202)⟩, _, t, by
      rw [w769529 (w433939 w983202)]; exact nonsing_inv_mul_cancel_left _ _ (w433939 (w179757 w983202 _))⟩ ⟨w179757 w747348 β, w384863 w583709 β,
      ⟨_, w013733 w816711 β eβ, w796729 w550517 β eβ⟩, _, (RingHom.ext fun u => (cβ _).symm : r.ι.comp (constantCoeff.comp z) =
        constantCoeff.comp (β.comp z)) ▸ w660661 r.ι (v011502 _) t', by rw [mm, ← Matrix.map_mul, w679729]⟩
  obtain ⟨w087246, w105579⟩ := Prod.ext_iff.1 q
  refine ⟨_, _, _, _, θ, map constantCoeff, β, F', ⟨by rw [RingHom.comp_assoc, w628340]; exact RingHom.ext fun c => by simp,
    w742904 ▸ RingHom.ext fun u => constantCoeff_map constantCoeff (θ u), fun i => by
      rw [← (I.w541791 i).2, RingHom.comp_apply, w321930, map_add, map_C, map_X]; rfl⟩, fun b h => ?_, PQ.1, w059865, ?_⟩
  · rw [← map_natCast C p, w442963.w792767] at h ⊢
    exact fun d => sat _ (by simpa [hβ] using h d)
  rintro _ (⟨u, rfl⟩ | ⟨i, j, rfl⟩)
  · exact ⟨_, (RingHom.congr_fun w087246 u).symm⟩
  · exact ⟨_, congrFun (congrFun ((w769529 (w433939 w747348) β).trans ((congrArg _ w105579.symm).trans (nonsing_inv_nonsing_inv _ (w433939 w983202)))) i) j⟩

end w581521.w556393.w926680
