import GMSConeTimes.MapLinkPaper
import SheffieldHamburger.Proofs.Subexp

/-!
# Non-vacuity of the finite-volume setting

Every closed window `[a, b]` of any word `X` is encoded by a planar map: by Sheffield's
`encodes_surjective` there is a rooted planar map `(M, r, T)` on `Fin (b − a + 1)` darts, with
a Mullin tree `Tt`, satisfying `WinEnc X a b M r T Tt`. So the hypotheses of `MapLinkFin*` and
`MapLinkInf3` are always satisfiable for closed windows (and, by `Sheffield.encodes_injective`,
determine `(M, r, T)` up to isomorphism).
-/

open Sheffield Sheffield.Proved Set

noncomputable section

namespace GMS
namespace MapLink

theorem gmsl_winEnc_exists {X : Seq} {a b : ℤ} (hab : a ≤ b)
    (hcl : window X a b = Reduced.empty) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ (M : CombMap (Fin (2 * n))) (r : Fin (2 * n))
      (T Tt : Finset (Fin (2 * n))), WinEnc X a b M r T Tt := by
  have hred : reduce (segment X a b) = Reduced.empty := hcl
  have hcnt : cntW (segment X a b) = 0 := by
    rw [← cntW_reduce, hred]; rfl
  have hev := SE.parity_cnt (segment X a b)
  rw [hcnt, add_zero, segment_length] at hev
  obtain ⟨m, hm⟩ := hev
  have hlen : (segment X a b).length = 2 * m.toNat := by
    rw [segment_length]; omega
  have hm1 : 1 ≤ m.toNat := by omega
  obtain ⟨M, r, T, hM, -, Tt, hE⟩ := encodes_surjective m.toNat hm1 _ hlen hred
  exact ⟨m.toNat, hm1, M, r, T, Tt, hM, hE⟩

end MapLink
end GMS
