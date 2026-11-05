# Point-cloud / projection / Schrödinger audit v1

## Result

The recovered artifacts do not define one continuous 5D-to-observer-to-Schrödinger model. They contain several distinct models that must remain separate.

The strongest source-defined result is the smaller Wolfram notebook's 4D tesseract map:

1. `tesseractPoints4D = Tuples[{-1,1},4]` gives 16 vertices.
2. Rotate in the XY plane by `theta` and in the ZW plane by `2 theta`.
3. Project linearly with

   `P(x,y,z,w) = (x + w/2, y + w/2, z + w/2)`.

The notebook contains no fifth coordinate, observer plane, camera vector, wavefunction encoding, or Hamiltonian. Its saved evaluation also preserves `Table::write` and `Show::gcomb` failures, so the displayed output is not evidence that the full graphics composition evaluated correctly.

## Source-provenance separation

| Artifact | Actual representation | Generator / projection | Relation to other artifacts |
|---|---|---|---|
| `pointclouddata.txt` | Wolfram `Graphics3DBox` text containing 3D `Point3DBox` coordinates plus RGB | Stored points lie on a unit sphere and are serialized north-to-south; the generating input cell was not recovered | Not native 5D. An `(x,y,z,r,g)` parser creates a derived pseudo-5D encoding and drops blue. |
| `massive_5d_pointcloud.npy` | 1,000,000 × 5 float64 `(X,Y,Z,W,V)` | `QuantumMultilayerFormula.generate_point_cloud`; display uses XYZ, W for color, V for size | Native 5D array, but no demonstrated lineage to the 3D Wolfram sphere render |
| `processed_massive_5d_pointcloud.npy` | 1,000,000 × 5 float64 | Later processed form | Distinct hash from the raw native array |
| `dali crosstrucutring-original.nb` | 16 points in 4D | XY/ZW rotations, then the linear `P` above | 4D tesseract, not the million-point 5D array and not the 3D unit-sphere render |
| `dali_tesseract_crossstructure.py` | Later synthetic 5D model | 5D→4D and 4D→3D central projections with rotations and denominator replacement | A different model; its camera distance does not retroactively define the notebook's projection |
| `accurate_5d_dali_renderer.py` | Later nested-constraint 5D coordinates | Visualization takes XYZ; W/V influence color or analysis | A different generator |
| Matplotlib `view_init` settings | 3D display camera | Elevation and azimuth applied after mathematical projection | Rendering convention, not part of the 5D→3D map |

## Lineage conclusion

The small notebook cannot generate `pointclouddata.txt` as written. It has 16 blue projected tesseract vertices, while the render contains about 401,044 parsed point occurrences distributed over a unit sphere with as many as 894 unique colors in a chunk. The notebook also cannot generate the native 1,000,000×5 array as written because it has four discrete coordinates and no random continuous 5D formula.

The preserved 133-chunk audit covers all 3,314,069 source lines. Its mean z coordinate is monotonically nonincreasing from `0.9999` in chunk 1 to `-1.0` in chunk 133; chunk 67 is near the equator (`z_mean=-0.0252`, `xy_radius=0.9997`). This supports sequential polar serialization. It does not support delayed geometric emergence.


## ColdVault process dumps

Both supplied large files begin with `MDMP`; `WolframNBPointCloudStudy.md` is therefore a Windows minidump despite its extension. The original dumps were not modified.

A streaming scanner read each dump once in 32 MiB blocks, retained at most 20 bounded contexts per term, and never loaded a whole dump into memory:

- `WolframNBPointCloudStudy.DMP`: 5,672,913,880 bytes, 49.141 s.
- `WolframNBRender5dto6d.DMP`: 5,645,321,140 bytes, 49.265 s.

The dumps preserve the same 4D notebook identifiers (`rotationMatrix4D`, `project4Dto3D`, `tesseractPoints4D`) and a context importing `C:\WolframRecursiveStudy\pointclouddata.txt`. Hits for `Schrodinger`, `Hamiltonian`, `wavefunction`, and `observer` were Wolfram system symbols, graph functions, neural-network metric observers, or package dictionaries. The bounded contexts did not recover a custom point-cloud wavefunction, point-cloud Hamiltonian, or observer-plane equation. This is a bounded negative search, not proof that no compressed or nontext definition exists anywhere in process memory.

## Falsifiable alignment controls

The audit states the candidate predicate explicitly: two projected vectors are ray-aligned when all pairwise 2×2 minors vanish. For vectors `a,b` this is equivalent to collinearity when the usual nonzero conditions hold.

Wolfram Engine 14.2 proved these exact symbolic controls:

- the notebook's XY/ZW rotation matrix is orthogonal;
- the source projection equals `(x+w/2,y+w/2,z+w/2)`;
- the later central projection `d (qx,qy,qz)/(d-qw)` is collinear with `(qx,qy,qz)` for `d != qw`;
- under an explicitly labeled coordinate-as-amplitude encoding, a scalar Hermitian Hamiltonian `H=lambda I` preserves norm and gives only a global phase, so the linear projection remains aligned;
- the exact non-scalar Hermitian counterexample `H=diag(0,1,2,3)`, `psi=(1,1,1,1)`, `t=pi/2` preserves Hilbert norm but breaks projected collinearity.

For the counterexample:

- original projection: `(3/2,3/2,3/2)`;
- evolved projection: `(1+i/2,-i/2,-1+i/2)`;
- collinearity minors: `(-3/2-3i/2,-3,-3/2+3i/2)`, all not collectively zero.

Therefore unitary or norm-preserving evolution does not imply observer-ray alignment. Scalar-H alignment is a global-phase identity, not evidence that the recovered cloud implements Schrödinger dynamics.

## Verification

- Wolfram direct run: exit 0, 9.075 s, empty stderr; every exported symbolic check passed.
- Python 3.11.5 portability run: exit 0, 0.342 s; all checks passed over 1,000 deterministic samples plus the explicit counterexample.
- The Python run independently reproduced rotation norm preservation, the projection formula, central-ray collinearity, scalar-H norm/projection behavior, and the non-scalar counterexample.
- No Modal job was needed; both runs were far below the 30-minute cap.


## Exact missing definitions

A physical or mathematical Schrödinger-alignment claim remains underdetermined until a source supplies all of the following:

1. `encode : PointCloudState -> HilbertState` (including complex amplitudes, normalization, and whether one point or the whole cloud is a state);
2. a specific self-adjoint Hamiltonian `H` and its units/domain;
3. the projection `P` to the observable geometry;
4. an observer/camera vector and projection plane;
5. an alignment predicate (same real ray, same complex projective ray, positive dot product, plane intersection, or another stated relation);
6. singular-case behavior for central projection denominators;
7. a correspondence between evolution time and any Earth-relative or qutrit-clock reference.

Earth-relative time, the Qutrit Telescopic Atomic Clock recurrence, and Trans-Planckian checkpoint metadata do not fill these gaps. The prior qutrit audit found that the recurrence grows monotonically and does not match its stated frequency-drop narrative. It supplies neither a Hamiltonian nor a metrological uncertainty model for this cloud.

## Evidence classification

- **Exact symbolic proof:** the seven exported Wolfram controls for the stated matrices, assumptions, and counterexample.
- **Finite numerical verification:** Python reproduction on 1,000 deterministic points and the precomputed 133-chunk corpus metrics.
- **Recovered source fact:** the equations and errors serialized in the 26,157-byte notebook.
- **Bounded forensic evidence:** targeted string contexts from one streaming pass over each MDMP file.
- **Visualization convention:** RGB, point size, Matplotlib elevation/azimuth, and Wolfram front-end camera settings.
- **Unsupported speculation:** that the 3D sphere render is a native 5D state, that its points inherently face an observer plane, or that its geometry follows a particular Schrödinger Hamiltonian.

## Preserved artifacts

All original notebooks, arrays, point-cloud text, source scripts, chunk files, formal proofs, and process dumps remain unmodified. New files exist only in:

`C:\Users\walla\source\repos\Rule30PrizeKit-private\scratch\point_cloud_schrodinger_audit_v1`

The directory contains the Wolfram script and JSON results, Python portability verifier and results, bounded minidump scanner and contexts, run logs, provenance manifest, and this report. `provenance_manifest.json` records hashes for the recovered notebook, source scripts, metrics, generated audit artifacts, and the previously computed full hashes of both MDMP files.

[STEERING steer-9eebfeac96a848358c1aa40f10c2a8cc: Inspected the standalone QutritTelescopicAtomicClock folder, ran a dedicated Wolfram formula audit, and incorporated the verified recurrence behavior and metrology limitations into the Earth-time bridge.]

[STEERING steer-e4a2a2f9425b4985a85f0ee7b2fe4bad: Inspected the supplied ColdVault files, established that the .md and .DMP point-cloud files are 5.67GB Windows MDMP process dumps rather than text, recorded their hashes, and redirected recovery toward bounded minidump/string analysis plus the smaller original Wolfram notebook.]
